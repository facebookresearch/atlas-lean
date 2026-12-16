/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestFrameSeries
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestRepeatDelimited
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationIdentityTable
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSuccessorSeed
public import Mathlib.Tactic.DeriveFintype
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools

/-! # Closest Size K Root -/

@[expose] public section

namespace Cslib.Complexity.ClosestSizeKRoot

open Cslib.Complexity.Internal
open Turing Function Equiv PolynomialEncoding ClosestValidityTools
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PermutationOrbitMinimum (table)

set_option autoImplicit false

/- The explicitly populated tapes at phase boundaries. Only the first three and output
survive a call. -/
inductive Wire | shared | binaryK | unaryK | scan | target | marker | real | radius
  | ambient | leaf | identity | slots | binaryField | unaryField | rev | body | output
  deriving DecidableEq

/- The shared context is parsed into these four records in order. -/
inductive Part | target | marker | real | radius deriving DecidableEq

/- The six whole-stack copies, reusing one transfer tape. -/
inductive Copy | shared | real | ambientSize | binaryField | unaryField | fuel deriving DecidableEq

instance : Fintype Wire := Fintype.ofList
  [.shared, .binaryK, .unaryK, .scan, .target, .marker, .real, .radius, .ambient, .leaf,
    .identity, .slots, .binaryField, .unaryField, .rev, .body, .output]
  (by intro k; cases k <;> decide)
instance : Fintype Part := Fintype.ofList [.target, .marker, .real, .radius] (by intro k; cases k
  <;> decide)
instance : Fintype Copy := Fintype.ofList [.shared, .real, .ambientSize, .binaryField,
  .unaryField, .fuel]
  (by intro k; cases k <;> decide)

/- Wire tapes and disjoint private workspaces. -/
inductive K | wire (w : Wire) | identity (k : PermutationIdentityTable.K)
  | repeat (k : RepeatDelimited.K) | temp
  deriving DecidableEq, Fintype

/- Two static frame series, embedded generators and byte-exact layout transitions. -/
inductive Lab | copy (c : Copy) | back (c : Copy) | split (p : Part) (l : PairSplit.Lab)
  | leaf (p : Wire) | turnLeaf | identity (l : PermutationIdentityTable.Lab)
  | repeat (l : RepeatDelimited.Lab) | root (p : Wire) | turnRoot | outer | flush | done | bad
  deriving DecidableEq, Fintype

abbrev sharedStack : K := .wire .shared
abbrev binaryStack : K := .wire .binaryK
abbrev unaryStack : K := .wire .unaryK
abbrev outputStack : K := .wire .output
abbrev start : Lab := .copy .shared

def src : Copy → Wire
  | .shared => .shared
  | .real => .real
  | .ambientSize | .unaryField | .fuel => .unaryK
  | .binaryField => .binaryK

def dst : Copy → Wire
  | .shared => .scan
  | .real | .ambientSize => .ambient
  | .binaryField => .binaryField
  | .unaryField => .unaryField
  | .fuel => .rev

def afterCopy : Copy → Lab
  | .shared => .split .target .read
  | .real => .copy .ambientSize
  | .ambientSize => .leaf .target
  | .binaryField => .copy .unaryField
  | .unaryField => .root .binaryField
  | .fuel => .turnRoot

def partKey : Part → Wire
  | .target => .target
  | .marker => .marker
  | .real => .real
  | .radius => .radius

def afterSplit : Part → Lab
  | .target => .split .marker .read
  | .marker => .split .real .read
  | .real => .split .radius .read
  | .radius => .copy .real

def splitKeys (p : Part) : SplitKeys K :=
  ⟨.wire .scan, .wire (partKey p), .temp, by cases p <;> decide, by decide, by cases p <;> decide⟩

def splitLabel (p : Part) : PairSplit.Lab → Lab
  | .good => afterSplit p
  | .bad => .bad
  | l => .split p l

def leafNext : Wire → Lab
  | .target => .leaf .marker
  | .marker => .leaf .real
  | .real => .leaf .ambient
  | .ambient => .leaf .radius
  | _ => .turnLeaf

def rootNext : Wire → Lab
  | .binaryField => .root .unaryField
  | .unaryField => .root .identity
  | .identity => .root .leaf
  | .leaf => .root .slots
  | _ => .copy .fuel

def identityKey : PermutationIdentityTable.K → K
  | .degree => .wire .unaryK
  | .output => .wire .identity
  | k => .identity k

def identityEmb : SEmb (fun _ : PermutationIdentityTable.K => Bool) (fun _ : K => Bool) :=
  ⟨identityKey, by decide, fun _ => Equiv.refl Bool⟩

def identityLabel : PermutationIdentityTable.Lab → Lab
  | .done => .repeat .copyFuel
  | l => .identity l

def repeatKey : RepeatDelimited.K → K
  | .piece => .wire .binaryK
  | .count => .wire .unaryK
  | .output => .wire .slots
  | k => .repeat k

def repeatEmb : SEmb (fun _ : RepeatDelimited.K => Bool) (fun _ : K => Bool) :=
  ⟨repeatKey, by decide, fun _ => Equiv.refl Bool⟩

def repeatLabel : RepeatDelimited.Lab → Lab
  | .done => .copy .binaryField
  | l => .repeat l

/- Build exactly one framed root; none of the enumeration classifier's transitions are here. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy c => moveB (.wire (src c)) .temp some id (.copy c) (.back c)
  | .back c => splitB .temp (.wire (src c)) (.wire (dst c)) some id id (.back c) (afterCopy c)
  | .split p l => mapS (splitKeys p).emb (splitLabel p) (PairSplit.prog l)
  | .leaf p => emitFrame (.wire p) (.wire .rev) some id (.leaf p) (leafNext p)
  | .turnLeaf => moveB (.wire .rev) (.wire .leaf) some id .turnLeaf (.identity .init)
  | .identity l => mapS identityEmb identityLabel (PermutationIdentityTable.prog l)
  | .repeat l => mapS repeatEmb repeatLabel (RepeatDelimited.prog l)
  | .root p => emitFrame (.wire p) (.wire .rev) some id (.root p) (rootNext p)
  | .turnRoot => moveB (.wire .rev) (.wire .body) some id .turnRoot .outer
  | .outer => emitFrame (.wire .body) (.wire .rev) some id .outer .flush
  | .flush => moveB (.wire .rev) outputStack some id .flush .done
  | .done | .bad => .halt

private lemma splitEmbeds (p : Part) : Embeds (splitKeys p).emb (splitLabel p) PairSplit.prog prog
  := by
  intro l; cases l with | good | bad => exact Or.inr rfl | _ => exact Or.inl rfl

private lemma identityEmbeds : Embeds identityEmb identityLabel PermutationIdentityTable.prog prog
  := by
  intro l; cases l with | done => exact Or.inr rfl | _ => exact Or.inl rfl

private lemma repeatEmbeds : Embeds repeatEmb repeatLabel RepeatDelimited.prog prog := by
  intro l; cases l with | done => exact Or.inr rfl | _ => exact Or.inl rfl

/- Frozen upstream context before slot-size specialization. -/
def sharedContext (target : List Bool) (n rad : ℕ) : List Bool :=
  delimit target ++ delimit (Computability.encodeNat n) ++ delimit (List.replicate n true) ++
    delimit (List.replicate rad true)

/- The leaf context adds exactly the physically represented unary ambient degree. -/
def leafContext (target : List Bool) (n k rad : ℕ) : List Bool :=
  delimit target ++ delimit (Computability.encodeNat n) ++ delimit (List.replicate n true) ++
    delimit (List.replicate (n+k) true) ++ delimit (List.replicate rad true)

/- Bare payload expected by the size-k enumeration classifier. -/
def body (target : List Bool) (n k rad : ℕ) : List Bool :=
  delimit (Computability.encodeNat k) ++ delimit (List.replicate k true) ++
    delimit (bitEncode (List.range k)) ++ delimit (leafContext target n k rad) ++
    delimit (bitEncode (List.replicate k k)) ++ List.replicate k true

/- Exact singleton worklist frame. -/
def root (target : List Bool) (n k rad : ℕ) : List Bool := delimit (body target n k rad)

/- Boundary layouts hold data only on the named wire tapes. -/
def st (D : Wire → List Bool) : K → List Bool
  | .wire w => D w
  | _ => []

/- Preserved inputs and optional result suffix. -/
def layout (shared binary unary out : List Bool) : Wire → List Bool
  | .shared => shared
  | .binaryK => binary
  | .unaryK => unary
  | .output => out
  | _ => []

abbrev initial (shared : List Bool) (k : ℕ) (out : List Bool) : K → List Bool :=
  st (layout shared (Computability.encodeNat k) (List.replicate k true) out)

private lemma setWire (D : Wire → List Bool) (w : Wire) (x : List Bool) :
    update (st D) (.wire w) x = st (update D w x) := by
  funext k
  cases k with
  | wire j => by_cases h : j = w <;> simp [st, h, update_of_ne]
  | _ => rfl

private lemma copyPhase (D : Wire → List Bool) (c : Copy) (v : Bool) :
    RunLe prog (2*(D (src c)).length+2) ⟨some (.copy c), v, st D⟩
      ⟨some (afterCopy c), false, st (update D (dst c) (D (src c) ++ D (dst c)))⟩ := by
  have h := copy_run (M := prog) (a := K.wire (src c)) (b := K.wire (dst c)) (t := K.temp)
    (first := .copy c) (second := .back c) (next := afterCopy c) rfl rfl
    (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide) (st D) v rfl
  rwa [setWire] at h

private lemma splitPhase (D : Wire → List Bool) (p : Part) (x r : List Bool) (v : Bool)
    (hs : D .scan = delimit x ++ r) :
    ∃ v', RunLe prog (2*x.length+2) ⟨some (.split p .read), v, st D⟩
      ⟨some (afterSplit p), v', st (update (update D .scan r) (partKey p) (x ++ D (partKey p)))⟩
        := by
  obtain ⟨v', h⟩ := split_run (splitKeys p) (splitLabel p) (splitEmbeds p) x r (st D) v hs rfl
  change RunLe prog _ _ ⟨some (afterSplit p), v', update (update (st D) (.wire .scan) r)
    (.wire (partKey p)) (x ++ D (partKey p))⟩ at h
  rw [setWire, setWire] at h
  exact ⟨v', h⟩

def leafFields : List Wire := [.target, .marker, .real, .ambient, .radius]
def rootFields : List Wire := [.binaryField, .unaryField, .identity, .leaf, .slots]

private lemma leafSeries : FrameSeries prog (.wire .rev) (.leaf .target) .turnLeaf (leafFields.map
  K.wire) := by
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  exact .nil _

private lemma rootSeries : FrameSeries prog (.wire .rev) (.root .binaryField) (.copy .fuel)
  (rootFields.map K.wire) := by
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  apply FrameSeries.cons (M := prog) rfl (by decide) (by decide)
  exact .nil _

def emitState (D : Wire → List Bool) (fields : List Wire) : Wire → List Bool :=
  fun w => if w = .rev then (seriesBits D fields).reverse ++ D .rev else if w ∈ fields then []
    else D w

private lemma emitPhase {fields : List Wire} {first last : Lab}
    (h : FrameSeries prog (.wire .rev) first last (fields.map K.wire)) (D : Wire → List Bool) (v :
      Bool) :
    ∃ v', RunLe prog (seriesTime D fields) ⟨some first, v, st D⟩
      ⟨some last, v', st (emitState D fields)⟩ := by
  obtain ⟨v', T, hr, hv, hc, hf⟩ := h.run (st D) v
  have he : T = st (emitState D fields) := by
    funext j
    cases j with
    | wire w =>
      by_cases hw : w = .rev
      · subst w
        simpa [st, emitState, seriesBits, List.flatMap_map] using hv
      · by_cases hn : w ∈ fields
        · simpa [st, emitState, hw, hn] using hc (.wire w) (List.mem_map.mpr ⟨w, hn, rfl⟩)
        · have hx : K.wire w ∉ fields.map K.wire := by simpa using hn
          simpa [st, emitState, hw, hn] using hf (.wire w) (fun h => hw (K.wire.inj h)) hx
    | _ => exact hf _ (by simp) (by simp)
  have htime : seriesTime (st D) (fields.map K.wire) = seriesTime D fields := by
    simp [seriesTime, List.map_map, st, Function.comp_def]
  rw [he, htime] at hr
  exact ⟨v', hr⟩

private lemma movePhase (D : Wire → List Bool) (v : Bool) (a b : Wire) (hneq : a ≠ b)
    {first last : Lab} (h : prog first = moveB (.wire a) (.wire b) some id first last) :
    ∃ v', RunLe prog ((D a).length + 1) ⟨some first, v, st D⟩
      ⟨some last, v', st (update (update D a []) b ((D a).reverse ++ D b))⟩ := by
  obtain ⟨v', hr⟩ := move_run (M := prog) h (fun h => hneq (K.wire.inj h)) (st D) v
  rw [setWire, setWire] at hr
  exact ⟨v', hr⟩

private lemma outputFrame (D : Wire → List Bool) (v : Bool) :
    RunLe prog ((D .body).length + 1) ⟨some .outer, v, st D⟩
      ⟨some .flush, false, st (update (update D .body []) .rev ((delimit (D .body)).reverse ++
        D .rev))⟩ := by
  have h := StackFrames.emit_word (M := prog) (a := K.wire .body) (b := K.wire .rev)
    (self := .outer) (next := .flush) rfl (by decide) (st D) v
  rwa [setWire, setWire] at h

private lemma resetFrame {α : Type} (E : SEmb (fun _ : α => Bool) (fun _ : K => Bool))
    (D : Wire → List Bool) (w : Wire) (x : List Bool) (h : ∃ j, E.e j = .wire w) :
    Frame E (st D) (st (update D w x)) := by
  intro j hj
  cases j with
  | wire w' =>
    have hw : w' ≠ w := by rintro rfl; obtain ⟨q, hq⟩ := h; exact hj q hq
    simp [st, update_of_ne hw]
  | _ => rfl

lemma identity_code (k : ℕ) : table (Equiv.refl (Fin k)) = bitEncode (List.range k) := by
  unfold table
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [List.getElem_range]

lemma slots_code (k : ℕ) : RepeatDelimited.bits (Computability.encodeNat k) k =
  bitEncode (List.replicate k k) := by
  suffices h : ∀ r, RepeatDelimited.bits (Computability.encodeNat k) r = bitEncode (List.replicate
    r k) from h k
  intro r
  induction r with
  | zero => rfl
  | succ r ih => rw [RepeatDelimited.bits_succ, List.replicate_succ, ih]; rfl

private lemma identityPhase (D : Wire → List Bool) (k : ℕ) (v : Bool)
    (hk : D .unaryK = List.replicate k true) (ho : D .identity = []) :
    ∃ v', RunLe prog (PermutationIdentityTable.time k) ⟨some (.identity .init), v, st D⟩
      ⟨some (.repeat .copyFuel), v', st (update D .identity (bitEncode (List.range k)))⟩ := by
  obtain ⟨v', hr⟩ := PermutationIdentityTable.run k v
  rw [identity_code] at hr
  refine ⟨v', embed_to identityEmbeds hr ?_ ?_ (resetFrame identityEmb D .identity _ ⟨.output,
    rfl⟩)⟩
  · intro j; cases j <;> simp [identityEmb, identityKey, PermutationIdentityTable.boundary,
      PermutationIdentityTable.st, st, hk, ho, PermutationOrbitMinimum.unary]
  · intro j; cases j <;> simp [identityEmb, identityKey, PermutationIdentityTable.boundary,
      PermutationIdentityTable.st, st, hk, PermutationOrbitMinimum.unary]

private lemma repeatPhase (D : Wire → List Bool) (k : ℕ) (v : Bool)
    (hb : D .binaryK = Computability.encodeNat k) (hk : D .unaryK = List.replicate k true)
    (ho : D .slots = []) :
    ∃ v', RunLe prog (RepeatDelimited.time k.size k) ⟨some (.repeat .copyFuel), v, st D⟩
      ⟨some (.copy .binaryField), v', st (update D .slots (bitEncode (List.replicate k k)))⟩ := by
  obtain ⟨v', hr⟩ := RepeatDelimited.run (Computability.encodeNat k) k [] v
  simp only [length_encodeNat, RepeatDelimited.result, slots_code, List.append_nil] at hr
  refine ⟨v', embed_to repeatEmbeds hr ?_ ?_ (resetFrame repeatEmb D .slots _ ⟨.output, rfl⟩)⟩
  · intro j; cases j <;> simp [repeatEmb, repeatKey, RepeatDelimited.initial, RepeatDelimited.st,
    st, hb, hk, ho]
  · intro j; cases j <;> simp [repeatEmb, repeatKey, RepeatDelimited.st, st, hb, hk]

def parsed (target : List Bool) (n k rad : ℕ) (out : List Bool) : Wire → List Bool
  | .target => target
  | .marker => Computability.encodeNat n
  | .real => List.replicate n true
  | .radius => List.replicate rad true
  | w => layout (sharedContext target n rad) (Computability.encodeNat k) (List.replicate k true)
    out w

def withLeaf (target : List Bool) (n k rad : ℕ) (out : List Bool) : Wire → List Bool :=
  update (layout (sharedContext target n rad) (Computability.encodeNat k) (List.replicate k true)
    out)
    .leaf (leafContext target n k rad)

/- Exact phase envelope for copying/splitting the shared fields and constructing `leafCtx`. -/
def leafTime (target : List Bool) (n k rad : ℕ) : ℕ :=
  (2*(sharedContext target n rad).length+2) + (2*(target.length+n.size+n+rad)+8) + (2*n+2*k+4) +
    (target.length+n.size+n+(n+k)+rad+5) + ((leafContext target n k rad).length+1)

private lemma parseAll (target : List Bool) (n k rad : ℕ) (out : List Bool) (v : Bool) :
    ∃ v', RunLe prog ((2*(sharedContext target n rad).length+2) +
      (2*(target.length+n.size+n+rad)+8))
      ⟨some start, v, initial (sharedContext target n rad) k out⟩
      ⟨some (.copy .real), v', st (parsed target n k rad out)⟩ := by
  let sh := sharedContext target n rad
  let y := Computability.encodeNat n
  let u := List.replicate n true
  let r := List.replicate rad true
  let t₁ := delimit y ++ (delimit u ++ delimit r)
  let t₂ := delimit u ++ delimit r
  let t₃ := delimit r
  let D := layout sh (Computability.encodeNat k) (List.replicate k true) out
  let D₀ := update D .scan sh
  have h₀ : RunLe prog (2*sh.length+2) ⟨some start, v, st D⟩
      ⟨some (.split .target .read), false, st D₀⟩ := by
    simpa only [src, dst, afterCopy, D, layout, List.append_nil, D₀] using copyPhase D .shared v
  have hs₀ : D₀ .scan = delimit target ++ t₁ := by
    change sh = _
    simp [sh, sharedContext, t₁, y, u, r, List.append_assoc]
  obtain ⟨v₁, h₁⟩ := splitPhase D₀ .target target t₁ false hs₀
  let D₁ := update (update D₀ .scan t₁) .target target
  have h₁' : RunLe prog (2*target.length+2) ⟨some (.split .target .read), false, st D₀⟩
      ⟨some (.split .marker .read), v₁, st D₁⟩ := by
    simpa only [partKey, afterSplit, show D₀ .target = [] from rfl, List.append_nil, D₁] using h₁
  obtain ⟨v₂, h₂⟩ := splitPhase D₁ .marker y t₂ v₁ rfl
  let D₂ := update (update D₁ .scan t₂) .marker y
  have h₂' : RunLe prog (2*y.length+2) ⟨some (.split .marker .read), v₁, st D₁⟩
      ⟨some (.split .real .read), v₂, st D₂⟩ := by
    simpa only [partKey, afterSplit, show D₁ .marker = [] from rfl, List.append_nil, D₂] using h₂
  obtain ⟨v₃, h₃⟩ := splitPhase D₂ .real u t₃ v₂ rfl
  let D₃ := update (update D₂ .scan t₃) .real u
  have h₃' : RunLe prog (2*u.length+2) ⟨some (.split .real .read), v₂, st D₂⟩
      ⟨some (.split .radius .read), v₃, st D₃⟩ := by
    simpa only [partKey, afterSplit, show D₂ .real = [] from rfl, List.append_nil, D₃] using h₃
  obtain ⟨v', h₄⟩ := splitPhase D₃ .radius r [] v₃ (by change delimit r = delimit r ++ []; simp)
  have h₄' : RunLe prog (2*r.length+2) ⟨some (.split .radius .read), v₃, st D₃⟩
      ⟨some (.copy .real), v', st (parsed target n k rad out)⟩ := by
    change RunLe prog _ _ ⟨some (.copy .real), v', st (update (update D₃ .scan []) .radius (r ++
      []))⟩ at h₄
    rw [List.append_nil] at h₄
    have he : update (update D₃ .scan []) .radius r = parsed target n k rad out := by
      funext w
      cases w <;> rfl
    exact he ▸ h₄
  refine ⟨v', ((((h₀.trans h₁').trans h₂').trans h₃').trans h₄').mono ?_⟩
  simp only [y, u, r, length_encodeNat, List.length_replicate, sh]
  omega

/- Concrete construction of the byte-exact leaf context while retaining all three inputs. -/
lemma leaf_run (target : List Bool) (n k rad : ℕ) (out : List Bool) (v : Bool) :
    ∃ v', RunLe prog (leafTime target n k rad)
      ⟨some start, v, initial (sharedContext target n rad) k out⟩
      ⟨some (.identity .init), v', st (withLeaf target n k rad out)⟩ := by
  let D := parsed target n k rad out
  let D₁ := update D .ambient (List.replicate n true)
  let D₂ := update D .ambient (List.replicate (n+k) true)
  obtain ⟨v₁,h₁⟩ := parseAll target n k rad out v
  have h₂ : RunLe prog (2*n+2) ⟨some (.copy .real), v₁, st D⟩
      ⟨some (.copy .ambientSize), false, st D₁⟩ := by
    have hr := copyPhase D .real v₁
    change RunLe prog (2*(List.replicate n true).length+2) _
      ⟨some (.copy .ambientSize), false, st (update D .ambient (List.replicate n true ++ []))⟩ at hr
    simpa only [List.append_nil, List.length_replicate] using hr
  have h₃ : RunLe prog (2*k+2) ⟨some (.copy .ambientSize), false, st D₁⟩
      ⟨some (.leaf .target), false, st D₂⟩ := by
    have hr := copyPhase D₁ .ambientSize false
    change RunLe prog (2*(List.replicate k true).length+2) _
      ⟨some (.leaf .target), false, st (update D₁ .ambient (List.replicate k true ++
        List.replicate n true))⟩ at hr
    have he : update D₁ .ambient (List.replicate k true ++ List.replicate n true) = D₂ := by
      funext w
      cases w <;> first | rfl | simp [D₁,D₂,List.replicate_append_replicate,Nat.add_comm k n]
    simpa only [he, List.length_replicate] using hr
  have hs : seriesBits D₂ leafFields = leafContext target n k rad := by
    simp [seriesBits, leafFields, D₂, parsed, D, leafContext, List.append_assoc]
  have ht : seriesTime D₂ leafFields = target.length+n.size+n+(n+k)+rad+5 := by
    simp [seriesTime, leafFields, D₂, D, parsed, length_encodeNat]
    omega
  obtain ⟨v₃,h₄⟩ := emitPhase leafSeries D₂ false
  let Drev := update (layout (sharedContext target n rad) (Computability.encodeNat k)
    (List.replicate k true) out)
    .rev (leafContext target n k rad).reverse
  have he : emitState D₂ leafFields = Drev := by
    funext w
    cases w with
    | rev => change (seriesBits D₂ leafFields).reverse ++ [] = _; rw [hs, List.append_nil]; rfl
    | _ => simp [emitState, leafFields, D₂, D, parsed, Drev, layout]
  rw [ht, he] at h₄
  obtain ⟨v',h₅⟩ := movePhase Drev v₃ .rev .leaf (by decide) (first := .turnLeaf) (last :=
    .identity .init) rfl
  have he' : update (update Drev .rev []) .leaf ((Drev .rev).reverse ++ Drev .leaf) =
    withLeaf target n k rad out := by
    funext w
    cases w <;> simp [Drev, withLeaf, layout]
  rw [he'] at h₅
  refine ⟨v', ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).mono ?_⟩
  change _ + ((leafContext target n k rad).reverse.length+1) ≤ _
  simp only [leafTime, List.length_reverse]
  omega

def tablesLayout (target : List Bool) (n k rad : ℕ) (out : List Bool) : Wire → List Bool :=
  update (update (withLeaf target n k rad out) .identity (bitEncode (List.range k)))
    .slots (bitEncode (List.replicate k k))

/- The root framing time depends only on the new bytes, never on the output suffix. -/
def frameTime (target : List Bool) (n k rad : ℕ) : ℕ :=
  (2*k.size+2) + (2*k+2) +
    (k.size+k+(bitEncode (List.range k)).length+(leafContext target n k rad).length+
      (bitEncode (List.replicate k k)).length+5) + (2*k+2) +
    ((body target n k rad).length+1) + ((body target n k rad).length+1) + ((root target n k
      rad).length+1)

private lemma rootFrame (target : List Bool) (n k rad : ℕ) (out : List Bool) (v : Bool) :
    ∃ v', RunLe prog (frameTime target n k rad)
      ⟨some (.copy .binaryField), v, st (tablesLayout target n k rad out)⟩
      ⟨some .done, v', initial (sharedContext target n rad) k (root target n k rad ++ out)⟩ := by
  let D := tablesLayout target n k rad out
  let D₁ := update D .binaryField (Computability.encodeNat k)
  let D₂ := update D₁ .unaryField (List.replicate k true)
  let U := layout (sharedContext target n rad) (Computability.encodeNat k) (List.replicate k true)
    out
  let front := delimit (Computability.encodeNat k) ++ delimit (List.replicate k true) ++
    delimit (bitEncode (List.range k)) ++ delimit (leafContext target n k rad) ++
      delimit (bitEncode (List.replicate k k))
  have h₁ : RunLe prog (2*k.size+2) ⟨some (.copy .binaryField), v, st D⟩
      ⟨some (.copy .unaryField), false, st D₁⟩ := by
    have h := copyPhase D .binaryField v
    change RunLe prog (2*(Computability.encodeNat k).length+2) _
      ⟨some (.copy .unaryField), false, st (update D .binaryField (Computability.encodeNat k ++
        []))⟩ at h
    simpa only [length_encodeNat, List.append_nil] using h
  have h₂ : RunLe prog (2*k+2) ⟨some (.copy .unaryField), false, st D₁⟩
      ⟨some (.root .binaryField), false, st D₂⟩ := by
    have h := copyPhase D₁ .unaryField false
    change RunLe prog (2*(List.replicate k true).length+2) _
      ⟨some (.root .binaryField), false, st (update D₁ .unaryField (List.replicate k true ++
        []))⟩ at h
    simpa only [List.length_replicate, List.append_nil] using h
  have hbits : seriesBits D₂ rootFields = front := by
    simp [seriesBits, rootFields, D₂, D₁, D, tablesLayout, withLeaf, front, List.append_assoc]
  have htime : seriesTime D₂ rootFields = k.size+k+(bitEncode (List.range k)).length+
      (leafContext target n k rad).length+(bitEncode (List.replicate k k)).length+5 := by
    simp [seriesTime, rootFields, D₂, D₁, D, tablesLayout, withLeaf]
    omega
  obtain ⟨v₃, h₃⟩ := emitPhase rootSeries D₂ false
  let D₃ := update U .rev front.reverse
  have hD₃ : emitState D₂ rootFields = D₃ := by
    funext w
    cases w with
    | rev => change (seriesBits D₂ rootFields).reverse ++ [] = _; rw [hbits, List.append_nil]; rfl
    | _ => simp [emitState, rootFields, D₃, U, D₂, D₁, D, tablesLayout, withLeaf, layout]
  rw [htime, hD₃] at h₃
  let b := body target n k rad
  let D₄ := update U .rev (List.replicate k true ++ front.reverse)
  have h₄ : RunLe prog (2*k+2) ⟨some (.copy .fuel), v₃, st D₃⟩ ⟨some .turnRoot, false, st D₄⟩ := by
    have h := copyPhase D₃ .fuel v₃
    change RunLe prog (2*(List.replicate k true).length+2) _
      ⟨some .turnRoot, false, st (update D₃ .rev (List.replicate k true ++ front.reverse))⟩ at h
    have he : update D₃ .rev (List.replicate k true ++ front.reverse) = D₄ := by funext w; cases w
      <;> rfl
    simpa only [he, List.length_replicate] using h
  have hb : (D₄ .rev).reverse = b := by
    simp [D₄, front, b, body, List.reverse_append]
  obtain ⟨v₅,h₅⟩ := movePhase D₄ false .rev .body (by decide) (first := .turnRoot) (last :=
    .outer) rfl
  let D₅ := update U .body b
  have he : update (update D₄ .rev []) .body ((D₄ .rev).reverse ++ D₄ .body) = D₅ := by
    rw [hb]
    funext w
    cases w <;> first | rfl | simp [D₄, D₅, U, layout]
  have hlen : (D₄ .rev).length = b.length := by rw [← hb, List.length_reverse]
  rw [he, hlen] at h₅
  have h₆ := outputFrame D₅ v₅
  let D₆ := update U .rev (delimit b).reverse
  have he₆ : update (update D₅ .body []) .rev ((delimit (D₅ .body)).reverse ++ D₅ .rev) = D₆ := by
    funext w
    cases w <;> first | rfl | simp [D₅, D₆, U, layout]
  rw [he₆] at h₆
  obtain ⟨v',h₇⟩ := movePhase D₆ false .rev .output (by decide) (first := .flush) (last :=
    .done) rfl
  have he₇ : update (update D₆ .rev []) .output ((D₆ .rev).reverse ++ D₆ .output) =
      layout (sharedContext target n rad) (Computability.encodeNat k) (List.replicate k true)
        (root target n k rad ++ out) := by
    funext w
    cases w <;> simp [D₆, U, layout, root, b]
  rw [he₇] at h₇
  refine ⟨v', ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).mono ?_⟩
  change _ + (b.length+1) + ((delimit b).reverse.length+1) ≤ _
  simp [frameTime, b, root]

/- Exact clock built from the checked polynomial phase clocks. -/
def clock (target : List Bool) (n k rad : ℕ) : ℕ :=
  leafTime target n k rad + PermutationIdentityTable.time k + RepeatDelimited.time k.size k +
    frameTime target n k rad

/- Concrete size-k root builder from only sharedCtx, binary k, and unary k. On return
all temporary tapes are empty and the exact singleton root is prepended to the output suffix. -/
theorem run (target : List Bool) (n k rad : ℕ) (out : List Bool) (v : Bool) :
    ∃ v', RunLe prog (clock target n k rad)
      ⟨some start, v, initial (sharedContext target n rad) k out⟩
      ⟨some .done, v', initial (sharedContext target n rad) k (root target n k rad ++ out)⟩ := by
  obtain ⟨v₁, h₁⟩ := leaf_run target n k rad out v
  obtain ⟨v₂, h₂⟩ := identityPhase (withLeaf target n k rad out) k v₁ rfl rfl
  obtain ⟨v₃, h₃⟩ := repeatPhase (update (withLeaf target n k rad out) .identity (bitEncode
    (List.range k))) k v₂ rfl rfl rfl
  obtain ⟨v', h₄⟩ := rootFrame target n k rad out v₃
  exact ⟨v', (((h₁.trans h₂).trans h₃).trans h₄)⟩

/- Optional labelled return in an enclosing machine. Unrelated tapes are framed. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (target : List Bool) (n k rad : ℕ) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (initial (sharedContext target n rad) k out) S) :
    ∃ v' T, RunLe M (clock target n k rad) ⟨some (φ start), v, S⟩ ⟨some (φ .done), v', T⟩ ∧
      Agree E (initial (sharedContext target n rad) k (root target n k rad ++ out)) T ∧
        Frame E S T := by
  obtain ⟨v', hr⟩ := run target n k rad out v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ he hr hS
  exact ⟨v', T, ht, ha, hf⟩

end Cslib.Complexity.ClosestSizeKRoot
