/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortSetupCorrect
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortWire
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildrenWithContext
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

/-! # Closest Short Inner -/

@[expose] public section

namespace Cslib.Complexity.ClosestShortInner

open Cslib.Complexity.Internal
open Turing Function Equiv
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord length_permWord)
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
  (SearchNode wireNode innerContext disagreement mem_disagreement permWord_bitLength_eq)

set_option autoImplicit false

/- The three fields in a node, in wire order. -/
inductive Part | target | mask | current
  deriving DecidableEq

instance : Fintype Part := Fintype.ofList [.target, .mask, .current] (by intro p; cases p <;>
  decide)

/- The two fields copied into the immutable context. -/
inductive Field | target | mask
  deriving DecidableEq

instance : Fintype Field := Fintype.ofList [.target, .mask] (by intro p; cases p <;> decide)

/- Input is also the unary child budget once parsing is complete. -/
inductive K | input | tmp | payload | acc | prep (k : ClosestShortSetup.K)
  | child (k : ClosestShortChildren.K) | pref (k : ClosestPrefixFrames.K)
  deriving DecidableEq, Fintype

/- All local control for one worklist node. -/
inductive Lab | split (p : Part) (l : PairSplit.Lab) | prep (l : ClosestShortSetup.Lab)
  | wrap (l : ClosestShortChildrenWithContext.Lab) | fuel
  | copy (p : Field) | back (p : Field) | frame (p : Field) | context
  | clean (expand : Bool) | yes | skip | children
  deriving DecidableEq, Fintype

/- Entry at the first (target) delimiter. -/
abbrev start : Lab := .split .target .read

/- Canonically encoded current row. -/
abbrev current : K := .prep (.pos (.source .a))
/- Canonically encoded fixed target row. -/
abbrev target : K := .prep (.pos (.source .b))
/- The fixed raw allowed-position mask. -/
abbrev mask : K := .child .mask
/- Output to the host: the ordered context-prefixed outer frames. -/
abbrev output : K := .pref .output

def slot : Part → K
  | .target => target
  | .mask => mask
  | .current => current

def field : Field → K
  | .target => target
  | .mask => mask

def splitKeys (p : Part) : SplitKeys K :=
  ⟨.input, slot p, .tmp, by cases p <;> decide, by decide, by cases p <;> decide⟩

def splitExit : Part → Lab
  | .target => .split .mask .read
  | .mask => .split .current .read
  | .current => .prep ClosestShortSetup.start

def splitLabel (p : Part) : PairSplit.Lab → Lab
  | .good => splitExit p
  | .bad => .skip
  | l => .split p l

def prepEmb : SEmb (fun _ : ClosestShortSetup.K => Bool) (fun _ : K => Bool) where
  e := K.prep
  inj _ _ h := K.prep.inj h
  ι _ := Equiv.refl Bool

def prepLabel : ClosestShortSetup.Lab → Lab
  | .done true => .yes
  | .done false => .fuel
  | l => .prep l

def childKey (k : ClosestShortChildren.K) : K :=
  if k = ClosestShortChildren.rowStack then current
  else if k = ClosestShortChildren.budgetStack then .input
  else .child k

private lemma childKey_injective : Function.Injective childKey := by
  intro a b h
  by_cases ha : a = ClosestShortChildren.rowStack <;> by_cases hb : b =
    ClosestShortChildren.rowStack <;>
    by_cases ha' : a = ClosestShortChildren.budgetStack <;>
    by_cases hb' : b = ClosestShortChildren.budgetStack <;> simp_all [childKey]

def wrapKey : ClosestShortChildrenWithContext.K → K
  | .gen k => childKey k
  | .pre k => .pref k

def wrapEmb : SEmb (fun _ : ClosestShortChildrenWithContext.K => Bool) (fun _ : K => Bool) where
  e := wrapKey
  inj a b h := by
    cases a with
    | gen a =>
      cases b with
      | gen b => exact congrArg _ (childKey_injective h)
      | pre b =>
        by_cases h₁ : a = ClosestShortChildren.rowStack <;>
          by_cases h₂ : a = ClosestShortChildren.budgetStack <;> simp [wrapKey, childKey, h₁,
            h₂] at h
    | pre a =>
      cases b with
      | gen b =>
        by_cases h₁ : b = ClosestShortChildren.rowStack <;>
          by_cases h₂ : b = ClosestShortChildren.budgetStack <;> simp [wrapKey, childKey, h₁,
            h₂] at h
      | pre b => exact congrArg _ (K.pref.inj h)
  ι _ := Equiv.refl Bool

def wrapLabel : ClosestShortChildrenWithContext.Lab → Lab
  | .pre .good => .clean true
  | .pre .bad => .skip
  | l => .wrap l

def afterFrame : Field → Lab
  | .target => .copy .mask
  | .mask => .context

def owned : List K := [.input, current, target, mask, .pref .context]

/- Parse target, mask, and row, run equality, and invoke the unchanged checked child generator
and prefix transducer on a nonterminal node. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .split p l => mapS (splitKeys p).emb (splitLabel p) (PairSplit.prog l)
  | .prep l => mapS prepEmb prepLabel (ClosestShortSetup.prog l)
  | .wrap l => mapS wrapEmb wrapLabel (ClosestShortChildrenWithContext.prog l)
  | .fuel => .peek .input (fun _ b => b.isSome) <| .branch id
      (.pop .input (fun _ _ => false) <| .goto fun _ => .copy .target)
      (.goto fun _ => .clean false)
  | .copy p => moveB (field p) .tmp some id (.copy p) (.back p)
  | .back p => splitB .tmp (field p) .payload some id id (.back p) (.frame p)
  | .frame p => emitFrame .payload .acc some id (.frame p) (afterFrame p)
  | .context => moveB .acc (.pref .context) some id .context (.wrap
    ClosestShortChildrenWithContext.start)
  | .clean ok => cleanS owned (.clean ok) (if ok then .children else .skip)
  | .yes | .skip | .children => .halt

private lemma embeds_split (p : Part) : Embeds (splitKeys p).emb (splitLabel p) PairSplit.prog
  prog := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

private lemma embeds_prep : Embeds prepEmb prepLabel ClosestShortSetup.prog prog := by
  intro l
  cases l with
  | done b => cases b <;> exact Or.inr rfl
  | _ => exact Or.inl rfl

private lemma embeds_wrap : Embeds wrapEmb wrapLabel ClosestShortChildrenWithContext.prog prog := by
  intro l
  cases l with
  | gen l => exact Or.inl rfl
  | pre l =>
    cases l with
    | good | bad => exact Or.inr rfl
    | _ => exact Or.inl rfl

/- Explicit boundary layout. Unmentioned tapes of all three subroutines are empty. -/
structure Data where
  input : List Bool := []
  target : List Bool := []
  mask : List Bool := []
  current : List Bool := []
  equalityMask : List Bool := []
  unprefixed : List Bool := []
  context : List Bool := []
  output : List Bool := []
  payload : List Bool := []
  acc : List Bool := []

/- Stack contents corresponding to the boundary fields. -/
def st (s : Data) : K → List Bool
  | .input => s.input
  | .tmp => []
  | .payload => s.payload
  | .acc => s.acc
  | .prep k => ClosestShortSetup.initial s.current s.target 0 s.equalityMask k
  | .child k => if k = .mask then s.mask else []
  | .pref k => ClosestPrefixFrames.initial s.unprefixed s.context s.output k

def put (p : Part) (v : List Bool) (s : Data) : Data :=
  match p with
  | .target => {s with target := v}
  | .mask => {s with mask := v}
  | .current => {s with current := v}

private lemma put_update (p : Part) (v : List Bool) (s : Data) :
    update (st s) (slot p) v = st (put p v s) := by
  funext k
  cases p <;> cases k with
  | prep k =>
    cases k with
    | pos k =>
      cases k with
      | source side | scan side | bits side => cases side <;> rfl
      | _ => rfl
    | near k => cases k <;> rfl
    | _ => rfl
  | child k =>
    by_cases h : k = .mask <;> simp [st, slot, put, h, update_of_ne]
  | pref k => cases k <;> rfl
  | _ => rfl

private lemma input_update (s : Data) (v : List Bool) :
    update (st s) .input v = st {s with input := v} := by funext k; cases k <;> rfl

private lemma parse_one (p : Part) (s : Data) (v w : List Bool) (a : Bool)
    (hi : s.input = delimit v ++ w) (he : st s (slot p) = []) :
    ∃ a', RunLe prog (2 * v.length + 2) ⟨some (.split p .read), a, st s⟩
      ⟨some (splitExit p), a', st (put p v {s with input := w})⟩ := by
  obtain ⟨a', h⟩ := split_run (splitKeys p) (splitLabel p) (embeds_split p) v w (st s) a hi rfl
  change RunLe prog _ _ ⟨some (splitExit p), a',
    update (update (st s) .input w) (slot p) (v ++ st s (slot p))⟩ at h
  rw [he, List.append_nil, input_update, put_update] at h
  exact ⟨a', h⟩

/- Layout after consuming exactly the three delimiter frames. -/
def parsed (x y m : List Bool) (r : ℕ) : Data :=
  {input := List.replicate r true, target := y, mask := m, current := x}

/- Parse the parent wire format: target frame, raw-mask frame, current frame, unary budget. -/
lemma parse_run (x y m : List Bool) (r : ℕ) (v : Bool) :
    ∃ v', RunLe prog (2 * (x.length + y.length + m.length) + 6)
      ⟨some start, v, st {input := delimit y ++ delimit m ++ delimit x ++ List.replicate r true}⟩
      ⟨some (.prep ClosestShortSetup.start), v', st (parsed x y m r)⟩ := by
  let tail := List.replicate r true
  let s₀ : Data := {input := delimit y ++ (delimit m ++ (delimit x ++ tail))}
  let s₁ : Data := {input := delimit m ++ (delimit x ++ tail), target := y}
  let s₂ : Data := {input := delimit x ++ tail, target := y, mask := m}
  obtain ⟨v₁, h₁⟩ := parse_one .target s₀ y (delimit m ++ (delimit x ++ tail)) v rfl rfl
  obtain ⟨v₂, h₂⟩ := parse_one .mask s₁ m (delimit x ++ tail) v₁ rfl rfl
  obtain ⟨v₃, h₃⟩ := parse_one .current s₂ x tail v₂ rfl rfl
  refine ⟨v₃, ?_⟩
  have hr := ((h₁.trans h₂).trans h₃).mono (B' := 2 * (x.length + y.length + m.length) +
    6) (by omega)
  simpa only [s₀, s₂, tail, put, parsed, splitExit, List.append_assoc] using hr

private lemma zero_disagreement {n : ℕ} (x y : Perm (Fin n)) :
    (disagreement x y).card ≤ 0 ↔ x = y := by
  constructor
  · intro h
    apply Equiv.ext
    intro i
    by_contra hne
    have hs := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
    have hi := mem_disagreement.mpr hne
    simp [hs] at hi
  · rintro rfl
    simp [Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace.disagreement]

/- Equality test using the checked short setup at allowance zero. -/
lemma equality_run {n : ℕ} (x y : Perm (Fin n)) (m : List Bool) (r : ℕ) (v : Bool) :
    let X := bitEncode (permWord x)
    let Y := bitEncode (permWord y)
    ∃ v', RunLe prog (ClosestShortSetup.time (X.length + Y.length) n 0)
      ⟨some (.prep ClosestShortSetup.start), v, st (parsed X Y m r)⟩
      ⟨some (if x = y then .yes else .fuel), v', st {parsed X Y m r with
        equalityMask := if x = y then ClosestShortSetup.neighborhoodWord 0 x y else []}⟩ := by
  let X := bitEncode (permWord x)
  let Y := bitEncode (permWord y)
  let s := parsed X Y m r
  let o := if (disagreement x y).card ≤ 3 * 0 then ClosestShortSetup.neighborhoodWord 0 x y ++
    [] else []
  obtain ⟨v', T, hr, hf, ha⟩ := ClosestShortSetup.run_permWord_embedded prepEmb prepLabel
    embeds_prep
    x y 0 [] v (st s) (by intro k; simp [prepEmb, st, s, parsed, X, Y])
  have he : T = st {s with equalityMask := o} := by
    funext k
    cases k with
    | prep j => simpa [prepEmb, st, s, parsed, o, X, Y] using ha j
    | _ => exact hf _ (fun j hn => K.noConfusion hn)
  rw [he] at hr
  have hx : (disagreement x y).card ≤ 3 * 0 ↔ x = y := by
    simpa only [Nat.mul_zero] using zero_disagreement x y
  by_cases h : x = y
  · have h' := hx.mpr h
    simp only [o, h', decide_true, ite_true, List.append_nil, prepLabel] at hr
    exact ⟨v', by simpa only [s, X, Y, h, ite_true] using hr⟩
  · have h' : ¬ (disagreement x y).card ≤ 3 * 0 := fun hh => h (hx.mp hh)
    simp only [o, h', decide_false, ite_false, prepLabel] at hr
    exact ⟨v', by simpa only [h, ite_false] using hr⟩

private lemma fuel_pop (x y m : List Bool) (r : ℕ) (v : Bool) :
    RunLe prog 1 ⟨some .fuel, v, st (parsed x y m (r + 1))⟩
      ⟨some (.copy .target), false, st (parsed x y m r)⟩ := by
  apply (Run.single ?_).le le_rfl
  apply congrArg (fun S => (⟨some (Lab.copy .target), false, S⟩ : TM2.Cfg _ Lab Bool))
  exact input_update (parsed x y m (r + 1)) (List.replicate r true)

private lemma skip_fuel (x y m : List Bool) (v : Bool) :
    RunLe prog 1 ⟨some .fuel, v, st (parsed x y m 0)⟩
      ⟨some (.clean false), false, st (parsed x y m 0)⟩ := (Run.single rfl).le le_rfl

private lemma clear_run (s : Data) (ok v : Bool) (B : ℕ)
    (h : s.input.length ≤ B ∧ s.current.length ≤ B ∧ s.target.length ≤ B ∧
      s.mask.length ≤ B ∧ s.context.length ≤ B)
    (hs : s.equalityMask = [] ∧ s.unprefixed = [] ∧ s.payload = [] ∧ s.acc = []) :
    RunLe prog (B + 1) ⟨some (.clean ok), v, st s⟩
      ⟨some (if ok then .children else .skip), false, st {output := s.output}⟩ := by
  have hr := MetaMathlibExt.TM2Program.clean_run (M := prog) (ks := owned)
    (self := .clean ok) (next := if ok then .children else .skip) rfl (by decide) B v (st s) (by
      intro k hk
      simp only [owned, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2)
  have he : (fun k => if k ∈ owned then [] else st s k) = st {output := s.output} := by
    funext k
    cases k with
    | prep k =>
      cases k with
      | pos k =>
        cases k with
        | source side | scan side | bits side => cases side <;> rfl
        | _ => rfl
      | near k => cases k <;> simp [st, owned, ClosestNeighborhoodMask.st, ClosestShortSetup.st, hs]
      | _ => rfl
    | pref k => cases k <;> simp [st, owned, ClosestPrefixFrames.st, hs]
    | child k => by_cases hk : k = .mask <;> simp [st, owned, hk]
    | _ => simp [st, owned, hs]
  exact he ▸ hr

def framing (f : Field) (s : Data) : List Bool :=
  match f with | .target => s.target | .mask => s.mask

private lemma frame_run (f : Field) (s : Data) (v : Bool) (he : s.payload = []) :
    RunLe prog (3 * (framing f s).length + 3)
      ⟨some (.copy f), v, st s⟩
      ⟨some (afterFrame f), false, st {s with acc := (delimit (framing f s)).reverse ++ s.acc}⟩ :=
        by
  have h₁ := copy_run (M := prog) (a := field f) (b := K.payload) (t := K.tmp)
    (first := .copy f) (second := .back f) (next := .frame f) rfl rfl
    (by cases f <;> decide) (by cases f <;> decide) (by decide) (st s) v rfl
  have hf : st s (field f) = framing f s := by cases f <;> rfl
  have hu : update (st s) .payload (framing f s) = st {s with payload := framing f s} := by
    funext k; cases k <;> rfl
  change RunLe prog _ _ ⟨some (.frame f), false, update (st s) .payload (st s (field f) ++
    s.payload)⟩ at h₁
  rw [hf, he, List.append_nil, hu] at h₁
  let t := {s with payload := framing f s}
  have h₂ := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .frame f) (next := afterFrame f) rfl (by decide) (st t) false
  have eu : update (update (st t) .payload []) .acc ((delimit (framing f s)).reverse ++ s.acc) =
      st {s with acc := (delimit (framing f s)).reverse ++ s.acc} := by
    funext k; cases k <;> simp [st, t, he]
  change RunLe prog ((framing f s).length + 1) _ ⟨some (afterFrame f), false,
    update (update (st t) .payload []) .acc ((delimit (framing f s)).reverse ++ s.acc)⟩ at h₂
  rw [eu] at h₂
  exact (h₁.trans h₂).mono (by omega)

private lemma make_context (s : Data) (v : Bool)
    (he : s.payload = [] ∧ s.acc = [] ∧ s.context = []) :
    ∃ v', RunLe prog (5 * (s.target.length + s.mask.length) + 9)
      ⟨some (.copy .target), v, st s⟩
      ⟨some (.wrap ClosestShortChildrenWithContext.start), v',
        st {s with context := delimit s.target ++ delimit s.mask}⟩ := by
  let t := {s with acc := (delimit s.target).reverse}
  let u := {s with acc := (delimit (s.target) ++ delimit (s.mask)).reverse}
  have h₁ := frame_run .target s v he.1
  have h₂ := frame_run .mask t false he.1
  have r₁ : RunLe prog (3 * s.target.length + 3) ⟨some (.copy .target), v, st s⟩
      ⟨some (.copy .mask), false, st t⟩ := by simpa [afterFrame, framing, t, he.2.1] using h₁
  have r₂ : RunLe prog (3 * s.mask.length + 3) ⟨some (.copy .mask), false, st t⟩
      ⟨some .context, false, st u⟩ := by simpa [afterFrame, framing, t, u, List.reverse_append]
        using h₂
  obtain ⟨v', h₃⟩ := move_run (M := prog) (a := K.acc) (b := K.pref .context)
    (self := .context) (next := .wrap ClosestShortChildrenWithContext.start) rfl (by decide) (st
      u) false
  have eu : update (update (st u) .acc []) (.pref .context)
      ((delimit s.target ++ delimit s.mask) ++ s.context) =
        st {s with context := delimit s.target ++ delimit s.mask} := by
    funext k
    cases k with
    | pref k => cases k <;> simp [st, u, he, ClosestPrefixFrames.st]
    | _ => simp [st, u, he]
  have h' : (st u .acc).length = 2 * (s.target.length + s.mask.length) + 2 := by
    simp only [st, u, List.length_reverse, List.length_append, length_delimit]; omega
  change RunLe prog ((st u .acc).length + 1) _ ⟨some (.wrap
    ClosestShortChildrenWithContext.start), v',
    update (update (st u) .acc []) (.pref .context)
      ((delimit s.target ++ delimit s.mask).reverse.reverse ++ s.context)⟩ at h₃
  rw [List.reverse_reverse, eu, h'] at h₃
  exact ⟨v', ((r₁.trans r₂).trans h₃).mono (by omega)⟩

private lemma wrapped_agree (s : Data) (r : ℕ) (h : s.input = List.replicate r true)
    (hu : s.unprefixed = []) :
    Agree wrapEmb (ClosestShortChildrenWithContext.initial s.mask s.current s.context r s.output)
      (st s) := by
  intro k
  cases k with
  | pre k => simp [wrapEmb, wrapKey, st, ClosestShortChildrenWithContext.st, hu]
  | gen k =>
    cases k with
    | move j =>
      cases j with
      | slot p => cases p <;> rfl
      | _ => simp [wrapEmb, wrapKey, childKey, st, ClosestShortChildrenWithContext.st,
          ClosestShortChildren.st, ClosestShortSetup.st, ClosestShortMove.st,
          ClosestPositionMask.st]
    | frame j => cases j <;> simp [wrapEmb, wrapKey, childKey, st,
        ClosestShortChildrenWithContext.st, ClosestShortChildren.st, ClosestChildFrame.st, h]
    | _ => simp [wrapEmb, wrapKey, childKey, st, ClosestShortChildrenWithContext.st,
      ClosestShortChildren.st]

private lemma wrapped_run (row : List ℕ) (y m ctx : List Bool) (r : ℕ) (v : Bool)
    (hm : m.length = row.length) :
    let x := bitEncode row
    ∃ v', RunLe prog (ClosestShortChildrenWithContext.bound x.length m.length r ctx.length)
      ⟨some (.wrap ClosestShortChildrenWithContext.start), v,
        st {parsed x y m r with context := ctx}⟩
      ⟨some (.clean true), v', st {parsed x y m r with
        context := ctx
        output := DepthFirst.frames (ClosestShortChildrenWithContext.contextualChildren row m ctx
          r)}⟩ := by
  let x := bitEncode row
  let s := {parsed x y m r with context := ctx}
  let o := DepthFirst.frames (ClosestShortChildrenWithContext.contextualChildren row m ctx r)
  obtain ⟨v', T, hr, hf, ha⟩ := ClosestShortChildrenWithContext.run_embedded wrapEmb wrapLabel
    embeds_wrap
    m row ctx r [] v hm (st s) (wrapped_agree s r rfl rfl)
  simp only [List.append_nil] at ha
  have hq := wrapped_agree {s with output := o} r rfl rfl
  have he : T = st {s with output := o} := by
    funext k
    by_cases hk : ∃ a, wrapEmb.e a = k
    · obtain ⟨a, rfl⟩ := hk
      exact (ha a).trans (hq a).symm
    · have hn (a) : wrapEmb.e a ≠ k := fun h => hk ⟨a, h⟩
      refine (hf k hn).trans ?_
      cases k with
      | pref j => exact (hn (.pre j) rfl).elim
      | _ => rfl
  exact ⟨v', he ▸ hr⟩

/- Child payload sequence before the immutable context is prepended. -/
def rawChildren (row : List ℕ) (mask : List Bool) (r : ℕ) : List (List Bool) :=
  ClosestShortChildren.children row mask r

/- Exact wire-level classifier, with the checked generator's deterministic order. -/
def outcome {n : ℕ} (y : Perm (Fin n)) (m : List Bool) (a : SearchNode n) : DepthFirst.Outcome :=
  if a.2 = y then .yes else
    match a.1 with
    | 0 => .skip
    | r + 1 => .children ((rawChildren (permWord a.2) m r).map (innerContext y m ++ ·))

private lemma child_frames (row : List ℕ) (m : List Bool) (r : ℕ) :
    ClosestShortChildren.framed row 0 m r = DepthFirst.frames (rawChildren row m r) := rfl

/- The local classifier packaged for the reusable depth-first host. -/
noncomputable def component : DepthFirst.Component K Lab where
  prog := prog
  input := .input
  output := output
  start := start
  yes := .yes
  skip := .skip
  children := .children
  yes_ne_skip := by decide
  yes_ne_children := by decide
  skip_ne_children := by decide
  halt_yes := rfl
  halt_skip := rfl
  halt_children := rfl
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

/- Uniform local work for a row of encoded length `w`, mask length `n` and budget at most `d`. -/
def localTime (w n d : ℕ) : ℕ :=
  (2 * (w + w + n) + 6) + ClosestShortSetup.time (w + w) n 0 + 1 +
    (5 * (w + n) + 9) + ClosestShortChildrenWithContext.bound w n d (2 * w + 2 * n + 2) +
    (2 * w + 2 * n + d + 3)

private lemma st_only_io (p o : List Bool) :
    st {input := p, output := o} = update (update (fun _ => []) .input p) output o := by
  funext k
  cases k with
  | prep j =>
    cases j with
    | pos j => cases j with
      | source side | scan side | bits side => cases side <;> rfl
      | _ => rfl
    | near j => cases j <;> rfl
    | _ => rfl
  | child j => by_cases h : j = .mask <;> simp [st, h]
  | pref j => cases j <;> rfl
  | _ => rfl

/- A concrete visit, with the exact ordered contextual child frames on expansion and clean
scratch on both nonaccepting exits. The local result does not assume the pure order bridge. -/
theorem local_run {n : ℕ} (y : Perm (Fin n)) (m : List Bool) (d : ℕ) (a : SearchNode n)
    (hm : m.length = n) (hd : a.1 ≤ d) :
    component.LocalRun (localTime (bitEncode (permWord y)).length n d)
      (wireNode (innerContext y m) a) (outcome y m a) := by
  obtain ⟨r, x⟩ := a
  let X := bitEncode (permWord x)
  let Y := bitEncode (permWord y)
  let w := Y.length
  let c := innerContext y m
  let W : ℕ := 2 * w + 2 * n + d + 2
  have hX' := permWord_bitLength_eq x y
  have hX : X.length = w := hX'
  have hc : c.length = 2 * w + 2 * n + 2 := by
    simp only [c, innerContext, List.length_append, length_delimit, hm, w, Y]
    omega
  obtain ⟨v₁, h₁⟩ := parse_run X Y m r false
  obtain ⟨v₂, h₂⟩ := equality_run x y m r v₁
  have hstart : st {input := wireNode c (r, x)} =
      update (fun _ : K => []) .input (wireNode c (r, x)) := by
    rw [st_only_io]
    funext k
    by_cases h : k = output
    · subst k; rfl
    · rw [update_of_ne h]
  have h₁' : RunLe prog (2 * (X.length + Y.length + m.length) + 6)
      ⟨some start, false, update (fun _ : K => []) .input (wireNode c (r, x))⟩
      ⟨some (.prep ClosestShortSetup.start), v₁, st (parsed X Y m r)⟩ := by
    rw [← hstart]
    exact h₁
  have hwhole := h₁'.trans h₂
  unfold DepthFirst.Component.LocalRun
  by_cases he : x = y
  · simp only [outcome, he, ite_true, component, DepthFirst.Component.exit]
    simp only [he, ite_true] at hwhole
    refine ⟨v₂, _, hwhole.mono ?_, trivial⟩
    simp [localTime, X, Y, hX', hm]
    omega
  · simp only [outcome, he, ite_false, component]
    simp only [he, ite_false] at hwhole
    cases r with
    | zero =>
      have h₃ := skip_fuel X Y m v₂
      have h₄ := clear_run (parsed X Y m 0) false false W
        (by simp only [parsed, List.replicate_zero, List.length_nil, hX, hm, w, W]; omega)
        (by simp [parsed])
      refine ⟨false, _, ((hwhole.trans h₃).trans h₄).mono ?_, ?_⟩
      · simp [localTime, X, Y, w, W, hX', hm]
        omega
      · change st {output := []} = _
        rw [st_only_io]
        funext k
        by_cases hi : k = output <;> by_cases hj : k = .input <;> simp_all [update_of_ne]
    | succ r =>
      have h₃ := fuel_pop X Y m r v₂
      let s := parsed X Y m r
      obtain ⟨v₃, h₄⟩ := make_context s false (by simp [s, parsed])
      obtain ⟨v₄, h₅⟩ := wrapped_run (permWord x) Y m c r v₃ (by rw [length_permWord, hm])
      let cs := ClosestShortChildrenWithContext.contextualChildren (permWord x) m c r
      let e := {s with context := c, output := DepthFirst.frames cs}
      have h₆ := clear_run e true v₄ W
        (by simp only [e, s, parsed, List.length_replicate, hX, hm, hc, W]; omega)
        (by simp [e, s, parsed])
      have h' : RunLe prog (5 * (Y.length + m.length) + 9)
          ⟨some (.copy .target), false, st s⟩
          ⟨some (.wrap ClosestShortChildrenWithContext.start), v₃, st {s with context := c}⟩ := h₄
      have hw := ((((hwhole.trans h₃).trans h').trans h₅).trans h₆)
      refine ⟨false, _, hw.mono ?_, ?_⟩
      · have hrd : r ≤ d := Nat.le_of_succ_le hd
        have hbound : ClosestShortChildrenWithContext.bound w n r c.length ≤
            ClosestShortChildrenWithContext.bound w n d c.length := by
          unfold ClosestShortChildrenWithContext.bound ClosestShortChildren.bound
            ClosestShortChildren.positionCost ClosestShortChildren.oneCost
          gcongr
        simp [localTime, X, Y, w, W, hX', hm, hc] at hbound ⊢
        omega
      · change st {output := DepthFirst.frames cs} = _
        rw [st_only_io]
        congr 1
        funext k
        by_cases hi : k = (.input : K) <;> simp_all [update_of_ne]

end Cslib.Complexity.ClosestShortInner
