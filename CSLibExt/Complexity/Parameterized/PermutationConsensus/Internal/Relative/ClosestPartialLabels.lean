/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPartialLabelClock
public import Mathlib.Tactic.DeriveFintype
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

/-! # Closest Partial Labels -/

@[expose] public section

namespace Cslib.Complexity.ClosestPartialLabels

open Cslib.Complexity.Internal
open Turing Function Equiv
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools
open PermutationOrbitMinimum (table unary)
open Cslib.Complexity.PermutationConsensus.ClosestSearch

set_option autoImplicit false

instance : Fintype Field := Fintype.ofList
  [.pattern, .targets, .marker, .realSize, .slotSize, .ambientSize, .radius, .slots]
  (by intro f; cases f <;> decide)

/- Shared phase-boundary tapes. The physical `input` tape is the remaining wire suffix. -/
inductive Wire | field (f : Field) | injection | candidate | failed | choices | context
  deriving DecidableEq, Fintype

abbrev ScanK := ClosestOuterRowScan.K PermutationPaddedDistance.K
abbrev ScanLab := ClosestOuterRowScan.Lab PermutationPaddedDistance.Lab

/- Every component has private scratch; its public ports mount onto shared wires. -/
inductive K | wire (w : Wire) | input | tmp | payload | acc | output
  | gap (j : ClosestGapCheck.K) | dummy (j : ClosestDummyLabels.K)
  | sparse (j : SparsePermutationExtension.K) | scan (j : ScanK)
  | support (j : PermutationSupportList.K) | gen (j : AssignmentChildren.K)
  deriving DecidableEq, Fintype

/- Parse, test completion, extend the sparse candidate, and scan the real targets. -/
inductive Lab | parse (f : Field) (l : PairSplit.Lab) | gap (l : ClosestGapCheck.Lab)
  | dummy (l : ClosestDummyLabels.Lab) | sparse (l : SparsePermutationExtension.Lab)
  | scan (l : ScanLab) | fuel | support (l : PermutationSupportList.Lab)
  | copy (f : Field) | back (f : Field) | emit (f : Field) | join
  | gen (l : AssignmentChildren.Lab) | clean (ok : Bool) | yes | skip | children
  deriving DecidableEq, Fintype

abbrev entry : Lab := .parse .pattern .read

def next (f : Field) : Lab :=
  match f with
  | .pattern => .parse .targets .read
  | .targets => .parse .marker .read
  | .marker => .parse .realSize .read
  | .realSize => .parse .slotSize .read
  | .slotSize => .parse .ambientSize .read
  | .ambientSize => .parse .radius .read
  | .radius => .parse .slots .read
  | .slots => .gap .copy

def afterFrame (f : Field) : Lab :=
  match f with
  | .pattern => .copy .targets
  | .targets => .copy .marker
  | .marker => .copy .realSize
  | .realSize => .copy .slotSize
  | .slotSize => .copy .ambientSize
  | .ambientSize => .copy .radius
  | .radius | .slots => .join

def fieldsKeys (f : Field) : SplitKeys K :=
  ⟨.input, .wire (.field f), .tmp, by simp, by decide, by simp⟩

def parseLabel (f : Field) : PairSplit.Lab → Lab
  | .good => next f
  | .bad => .skip
  | l => .parse f l

/- A mounted port is recognized by a partial injection in both directions. All other keys
stay in their original component's disjoint private space. -/
def mount {α : Type} (base : α → K) (hbase : Injective base)
    (p : α → Option Wire) (back : Wire → Option α)
    (hback : ∀ x w, p x = some w → back w = some x)
    (hsep : ∀ x w, base x ≠ .wire w) : SEmb (fun _ : α => Bool) (fun _ : K => Bool) where
  e x := (p x).elim (base x) K.wire
  inj x y h := by
    cases hx : p x with
    | none =>
      cases hy : p y with
      | none => exact hbase (by simpa only [hx, hy, Option.elim_none] using h)
      | some w => exact (hsep x w (by simpa only [hx, hy, Option.elim_none, Option.elim_some]
        using h)).elim
    | some w =>
      cases hy : p y with
      | none => exact (hsep y w (by simpa only [hx, hy, Option.elim_none, Option.elim_some] using
        h.symm)).elim
      | some u =>
        have he : w = u := K.wire.inj (by simpa only [hx, hy, Option.elim_some] using h)
        subst u
        exact Option.some.inj ((hback x w hx).symm.trans (hback y w hy))
  ι _ := Equiv.refl Bool

private lemma somePort {α : Type} {a b : Wire} {x : α} {f : Wire → Option α}
    (h : some a = some b) (hf : f a = some x) : f b = some x := by
  rw [← Option.some.inj h]
  exact hf

def gapPort : ClosestGapCheck.K → Option Wire
  | .source => some (.field .slots)
  | .limit => some (.field .marker)
  | _ => none

def gapBack : Wire → Option ClosestGapCheck.K
  | .field .slots => some .source
  | .field .marker => some .limit
  | _ => none

def gapE : SEmb (fun _ : ClosestGapCheck.K => Bool) (fun _ : K => Bool) :=
  mount K.gap (fun _ _ h => K.gap.inj h) gapPort gapBack
    (by intro x w h; cases x <;> simp [gapPort] at h <;> subst w <;> rfl) (by intro; simp)

def gapLabel : ClosestGapCheck.Lab → Lab
  | .done true => .dummy .copyRows
  | .done false => .clean false
  | l => .gap l

def dummyPort : ClosestDummyLabels.K → Option Wire
  | .source => some (.field .slots)
  | .compare (.word .b) => some (.field .marker)
  | .output => some .injection
  | _ => none

def dummyBack : Wire → Option ClosestDummyLabels.K
  | .field .slots => some .source
  | .field .marker => some ClosestDummyLabels.marker
  | .injection => some .output
  | _ => none

def dummyE : SEmb (fun _ : ClosestDummyLabels.K => Bool) (fun _ : K => Bool) :=
  mount K.dummy (fun _ _ h => K.dummy.inj h) dummyPort dummyBack (by
    intro x w h
    cases x with
    | compare j => cases j with
      | word q => cases q <;> first | exact somePort h rfl | cases h
      | _ => cases h
    | _ => first | exact somePort h rfl | cases h) (by intro; simp)

def dummyLabel : ClosestDummyLabels.Lab → Lab
  | .done => .sparse .init
  | .bad => .skip
  | l => .dummy l

def sparsePort : SparsePermutationExtension.K → Option Wire
  | .ambientDegree => some (.field .ambientSize)
  | .entry .tableA => some (.field .pattern)
  | .entry .slots => some (.field .slotSize)
  | .entry (.find .source) => some .injection
  | .output => some .candidate
  | _ => none

def sparseBack : Wire → Option SparsePermutationExtension.K
  | .field .ambientSize => some .ambientDegree
  | .field .pattern => some (.entry .tableA)
  | .field .slotSize => some (.entry .slots)
  | .injection => some (.entry (.find .source))
  | .candidate => some .output
  | _ => none

def sparseE : SEmb (fun _ : SparsePermutationExtension.K => Bool) (fun _ : K => Bool) :=
  mount K.sparse (fun _ _ h => K.sparse.inj h) sparsePort sparseBack (by
    intro x w h
    cases x with
    | entry j => cases j with
      | find q => cases q <;> first | exact somePort h rfl | cases h
      | _ => first | exact somePort h rfl | cases h
    | _ => first | exact somePort h rfl | cases h) (by intro; simp)

def sparseLabel : SparsePermutationExtension.Lab → Lab
  | .done => .scan .copy
  | .bad => .skip
  | l => .sparse l

def scanPort : ScanK → Option Wire
  | .rows => some (.field .targets)
  | .inner (.wire .candidate) => some .candidate
  | .inner (.wire .tested) => some .failed
  | .inner (.wire .radius) => some (.field .radius)
  | _ => none

def scanBack : Wire → Option ScanK
  | .field .targets => some .rows
  | .candidate => some (.inner (.wire .candidate))
  | .failed => some (.inner (.wire .tested))
  | .field .radius => some (.inner (.wire .radius))
  | _ => none

def scanE : SEmb (fun _ : ScanK => Bool) (fun _ : K => Bool) :=
  mount K.scan (fun _ _ h => K.scan.inj h) scanPort scanBack (by
    intro x w h
    cases x with
    | inner j => cases j with
      | wire q => cases q <;> first | exact somePort h rfl | cases h
      | _ => cases h
    | _ => first | exact somePort h rfl | cases h) (by intro; simp)

def scanLabel : ScanLab → Lab
  | .all => .yes
  | .firstFail => .fuel
  | l => .scan l

def supportPort : PermutationSupportList.K → Option Wire
  | .source => some .failed
  | .degree => some (.field .realSize)
  | .output => some .choices
  | _ => none

def supportBack : Wire → Option PermutationSupportList.K
  | .failed => some .source
  | .field .realSize => some .degree
  | .choices => some .output
  | _ => none

def supportE : SEmb (fun _ : PermutationSupportList.K => Bool) (fun _ : K => Bool) :=
  mount K.support (fun _ _ h => K.support.inj h) supportPort supportBack
    (by intro x w h; cases x <;> simp [supportPort] at h <;> subst w <;> rfl) (by intro; simp)

def supportLabel : PermutationSupportList.Lab → Lab
  | .done => .copy .pattern
  | .bad => .skip
  | l => .support l

def genKey : AssignmentChildren.K → K
  | .rep .row => .wire (.field .slots)
  | .labels => .wire .choices
  | .marker => .wire (.field .marker)
  | .pref .context => .wire .context
  | .frame .budget => .input
  | .pref .output => .output
  | j => .gen j

def genRecover : K → Option AssignmentChildren.K
  | .wire (.field .slots) => some (.rep .row)
  | .wire .choices => some .labels
  | .wire (.field .marker) => some .marker
  | .wire .context => some (.pref .context)
  | .input => some (.frame .budget)
  | .output => some (.pref .output)
  | .gen j => some j
  | _ => none

def genE : SEmb (fun _ : AssignmentChildren.K => Bool) (fun _ : K => Bool) where
  e := genKey
  inj x y h := by
    have hh (j : AssignmentChildren.K) : genRecover (genKey j) = some j := by
      cases j with
      | rep z => cases z <;> rfl
      | frame z => cases z <;> rfl
      | pref z => cases z <;> rfl
      | _ => rfl
    exact Option.some.inj ((hh x).symm.trans ((congrArg genRecover h).trans (hh y)))
  ι _ := Equiv.refl Bool

def genLabel : AssignmentChildren.Lab → Lab
  | .done => .clean true
  | .bad => .skip
  | l => .gen l

def cleanup : List K := .input ::
  ((contextFields ++ [Field.slots]).map fun f => K.wire (.field f)) ++
    [.wire .injection, .wire .candidate, .wire .failed, .wire .choices, .wire .context]

/- Uniform transition program, independent of numerical sizes. -/
noncomputable def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .parse f l => mapS (fieldsKeys f).emb (parseLabel f) (PairSplit.prog l)
  | .gap l => mapS gapE gapLabel (ClosestGapCheck.prog l)
  | .dummy l => mapS dummyE dummyLabel (ClosestDummyLabels.prog l)
  | .sparse l => mapS sparseE sparseLabel (SparsePermutationExtension.prog l)
  | .scan l => mapS scanE scanLabel (ClosestOuterRowScan.prog (PermutationPaddedDistanceScan.inner
    0 0) l)
  | .support l => mapS supportE supportLabel (PermutationSupportList.prog l)
  | .gen l => mapS genE genLabel (AssignmentChildren.prog l)
  | .fuel => .peek .input (fun _ p => p.isSome) <| .branch id
      (.pop .input (fun _ _ => false) <| .goto fun _ => .support .copy)
      (.goto fun _ => .clean false)
  | .copy f => moveB (.wire (.field f)) .tmp some id (.copy f) (.back f)
  | .back f => splitB .tmp (.wire (.field f)) .payload some id id (.back f) (.emit f)
  | .emit f => emitFrame .payload .acc some id (.emit f) (afterFrame f)
  | .join => moveB .acc (.wire .context) some id .join (.gen AssignmentChildren.start)
  | .clean ok => cleanS cleanup (.clean ok) (if ok then .children else .skip)
  | .yes | .skip | .children => .halt

private lemma parseEmbeds (f : Field) : Embeds (fieldsKeys f).emb (parseLabel f) PairSplit.prog
  prog := by
  intro j; cases j with | good | bad => exact Or.inr rfl | _ => exact Or.inl rfl
private lemma gapEmbeds : Embeds gapE gapLabel ClosestGapCheck.prog prog := by
  intro j; cases j with | done b => cases b <;> exact Or.inr rfl | _ => exact Or.inl rfl
private lemma dummyEmbeds : Embeds dummyE dummyLabel ClosestDummyLabels.prog prog := by
  intro j; cases j with | done | bad => exact Or.inr rfl | _ => exact Or.inl rfl
private lemma sparseEmbeds : Embeds sparseE sparseLabel SparsePermutationExtension.prog prog := by
  intro j; cases j with | done | bad => exact Or.inr rfl | _ => exact Or.inl rfl
private lemma scanEmbeds (n k : ℕ) :
    Embeds scanE scanLabel (ClosestOuterRowScan.prog (PermutationPaddedDistanceScan.inner n k))
      prog := by
  intro j; cases j with | all | firstFail => exact Or.inr rfl | _ => exact Or.inl rfl
private lemma supportEmbeds : Embeds supportE supportLabel PermutationSupportList.prog prog := by
  intro j; cases j with | done | bad => exact Or.inr rfl | _ => exact Or.inl rfl
private lemma genEmbeds : Embeds genE genLabel AssignmentChildren.prog prog := by
  intro j; cases j with | done | bad => exact Or.inr rfl | _ => exact Or.inl rfl

/- Explicit phase boundary: all component-private tapes, and the copy buffer, are empty. -/
def st (D : Wire → List Bool) (input payload acc out : List Bool) : K → List Bool
  | .wire w => D w
  | .input => input
  | .payload => payload
  | .acc => acc
  | .output => out
  | _ => []

abbrev phase (D : Wire → List Bool) (input : List Bool) : K → List Bool := st D input [] [] []

def install (fs : List Field) (w : Field → List Bool) (D : Wire → List Bool) : Wire → List Bool
  | .field f => if f ∈ fs then w f else D (.field f)
  | j => D j

private lemma parseOne (f : Field) (D : Wire → List Bool) (x r : List Bool) (v : Bool)
    (he : D (.field f) = []) :
    ∃ v', RunLe prog (2 * x.length + 2) ⟨some (.parse f .read), v, phase D (delimit x ++ r)⟩
      ⟨some (next f), v', phase (update D (.field f) x) r⟩ := by
  obtain ⟨v', h⟩ := split_run (fieldsKeys f) (parseLabel f) (parseEmbeds f) x r
    (phase D (delimit x ++ r)) v rfl rfl
  change RunLe prog _ _ ⟨some (next f), v', update (update (phase D (delimit x ++ r)) .input r)
    (.wire (.field f)) (x ++ D (.field f))⟩ at h
  have hd : update (update (phase D (delimit x ++ r)) .input r) (.wire (.field f)) (x ++
    D (.field f)) =
      phase (update D (.field f) x) r := by
    funext j
    cases j with
    | wire w => by_cases hw : w = .field f <;> simp [hw, st, he, update_of_ne]
    | _ => rfl
  exact ⟨v', hd ▸ h⟩

inductive Schedule : List Field → Lab → Prop
  | endGap : Schedule [] (.gap .copy)
  | advance {f : Field} {fs : List Field} : Schedule fs (next f) → Schedule (f :: fs) (.parse f
    .read)

private lemma orderedSchedule : Schedule (contextFields ++ [Field.slots]) entry :=
  .advance (.advance (.advance (.advance (.advance (.advance (.advance (.advance .endGap)))))))

/- Parser clock: one checked splitter for each frame. -/
def parseTime (fs : List Field) (w : Field → List Bool) : ℕ :=
  (fs.map fun f => 2 * (w f).length + 2).sum

private lemma parseSchedule {fs : List Field} {l : Lab} (hs : Schedule fs l)
    (w : Field → List Bool) (r : List Bool) (v : Bool) (D : Wire → List Bool)
    (hn : fs.Nodup) (he : ∀ f ∈ fs, D (.field f) = []) :
    ∃ v', RunLe prog (parseTime fs w) ⟨some l, v, phase D (fs.flatMap (fun f => delimit (w f)) ++
      r)⟩
      ⟨some (.gap .copy), v', phase (install fs w D) r⟩ := by
  induction hs generalizing v D with
  | endGap => exact ⟨v, by rw [show install [] w D = D by funext j; cases j <;> rfl]; exact ⟨0,
    le_rfl, rfl⟩⟩
  | @advance f fs _ ih =>
    let tail := fs.flatMap (fun f => delimit (w f)) ++ r
    obtain ⟨v₁, h₁⟩ := parseOne f D (w f) tail v (he f List.mem_cons_self)
    obtain ⟨hnot, hno⟩ := List.nodup_cons.mp hn
    have ht (a : Field) (ha : a ∈ fs) : update D (.field f) (w f) (.field a) = [] := by
      have hne : a ≠ f := fun h => hnot (h ▸ ha)
      simpa [update_of_ne, hne] using he a (List.mem_cons_of_mem _ ha)
    obtain ⟨v₂, h₂⟩ := ih v₁ (update D (.field f) (w f)) hno ht
    have hk : install fs w (update D (.field f) (w f)) = install (f :: fs) w D := by
      funext j
      cases j with
      | field a => by_cases ha : a = f <;> by_cases hb : a ∈ fs <;> simp [install, ha, hb,
        update_of_ne]
      | _ => rfl
    refine ⟨v₂, ?_⟩
    simpa only [tail, List.flatMap_cons, List.append_assoc, hk, parseTime, List.map_cons,
      List.sum_cons] using h₁.trans h₂

/- Decoded static tapes, with all derived tapes empty. -/
def fieldsState {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (p : Partial n k) : Wire → List Bool
  | .field f => fieldBits a rad qs p f
  | _ => []

/- Concrete parser of the frozen wire payload, leaving untouched unary node fuel. -/
theorem parse_run {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (node : PatternNode n k) (v : Bool) :
    let fs := contextFields ++ [Field.slots]
    ∃ v', RunLe prog (parseTime fs (fieldBits a rad qs node.2))
      ⟨some entry, v, phase (fun _ => []) (wireNode a rad qs node)⟩
      ⟨some (.gap .copy), v', phase (fieldsState a rad qs node.2) (List.replicate node.1 true)⟩ :=
        by
  obtain ⟨v', h⟩ := parseSchedule orderedSchedule (fieldBits a rad qs node.2)
    (List.replicate node.1 true) v (fun _ => []) (by decide) (by simp)
  have he : install (contextFields ++ [Field.slots]) (fieldBits a rad qs node.2) (fun _ => []) =
      fieldsState a rad qs node.2 := by
    funext j
    cases j with
    | field f => cases f <;> rfl
    | _ => rfl
  rw [he] at h
  exact ⟨v', by simpa only [wire_eq_fields] using h⟩

private lemma resolve {α : Type} (E : SEmb (fun _ : α => Bool) (fun _ : K => Bool))
    {S T U : K → List Bool} {B : α → List Bool} (hf : Frame E S T)
    (hfa : Frame E S U) (ht : Agree E B T) (hu : Agree E B U) : T = U := by
  funext k
  by_cases hk : ∃ j, E.e j = k
  · obtain ⟨j, rfl⟩ := hk
    exact (ht j).trans (hu j).symm
  · have hne (j) : E.e j ≠ k := fun h => hk ⟨j, h⟩
    exact (hf k hne).trans (hfa k hne).symm

private lemma updateFrame {α : Type} (E : SEmb (fun _ : α => Bool) (fun _ : K => Bool))
    (D : Wire → List Bool) (r : List Bool) (w : Wire) (x : List Bool) (h : ∃ j, E.e j = .wire w) :
    Frame E (phase D r) (phase (update D w x) r) := by
  intro k hk
  cases k with
  | wire u =>
    have he : u ≠ w := by rintro rfl; obtain ⟨j, hj⟩ := h; exact hk j hj
    simp [st, update_of_ne he]
  | _ => rfl

variable {n k : ℕ}

/- Run the actual increasing-completion test on the decoded slot word. -/
lemma gap_run (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (node : PatternNode n k) (v
  : Bool) :
    let D := fieldsState a rad qs node.2
    ∃ v', RunLe prog (ClosestGapCheck.time n (packedSlots node.2))
      ⟨some (.gap .copy), v, phase D (unary node.1)⟩
      ⟨some (if (fillIncreasing n (partialValues node.2) 0).isSome then .dummy .copyRows else
        .clean false),
        v', phase D (unary node.1)⟩ := by
  let D := fieldsState a rad qs node.2
  have ha : Agree gapE (ClosestGapCheck.initial n (packedSlots node.2)) (phase D (unary node.1))
    := by
    intro j
    cases j <;> simp [gapE, mount, gapPort, st, D, fieldsState, fieldBits,
      ClosestGapCheck.initial, ClosestGapCheck.layout,
        MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  obtain ⟨T, hr, hb, hf⟩ := ClosestGapCheck.run_embedded gapE gapLabel gapEmbeds n (packedSlots
    node.2) v
    (phase D (unary node.1)) ha
  have he := resolve gapE hf (fun _ _ => rfl) hb ha
  rw [he, gap_eq] at hr
  cases h : (fillIncreasing n (partialValues node.2) 0).isSome <;> exact ⟨false, by simpa [h,
    gapLabel] using hr⟩

/- The slot labels are concretely expanded after the successful completion test. -/
lemma dummy_run (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (node : PatternNode n k)
  (v : Bool) :
    let D := fieldsState a rad qs node.2
    ∃ v', RunLe prog (ClosestDummyLabels.time n (packedSlots node.2))
      ⟨some (.dummy .copyRows), v, phase D (unary node.1)⟩
      ⟨some (.sparse .init), v', phase (update D .injection (bitEncode (dummyFill n 0 (packedSlots
        node.2))))
        (unary node.1)⟩ := by
  let D := fieldsState a rad qs node.2
  let F := update D .injection (bitEncode (dummyFill n 0 (packedSlots node.2)))
  have agree (o : List Bool) : Agree dummyE (ClosestDummyLabels.st (bitEncode (packedSlots node.2))
      (Computability.encodeNat n) [] [] [] [] [] o) (phase (update D .injection o) (unary node.1))
        := by
    intro j
    cases j with
    | compare z =>
      cases z with
      | word s => cases s <;> simp [dummyE, mount, dummyPort, D, st, fieldsState, fieldBits,
        ClosestDummyLabels.st,
          DensestKSubgraph.Internal.KeepOrder.st, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
      | work s => cases s <;> rfl
      | temp => rfl
    | _ => simp [dummyE, mount, dummyPort, D, st, fieldsState, fieldBits, ClosestDummyLabels.st]
  have h0 : update D .injection [] = D := by funext j; cases j <;> rfl
  have hi := agree []
  rw [h0] at hi
  obtain ⟨v', T, hr, ha, hf⟩ := ClosestDummyLabels.run_embedded dummyE dummyLabel dummyEmbeds
    n (packedSlots node.2) [] v (phase D (unary node.1)) hi
  simp only [ClosestDummyLabels.result, List.append_nil] at ha
  have he := resolve dummyE hf (updateFrame dummyE D (unary node.1) .injection _ ⟨.output, rfl⟩)
    ha (agree (bitEncode (dummyFill n 0 (packedSlots node.2))))
  exact ⟨v', he ▸ hr⟩

/- Exact sparse extension from the already produced injection code. -/
lemma sparse_run (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (node : PatternNode n k)
    (e : Fin k ↪ Fin n) (h : Compatible node.2 e) (v : Bool) :
    let i := injection node.2 e h
    let D := update (fieldsState a rad qs node.2) .injection
      (bitEncode (dummyFill n 0 (packedSlots node.2)))
    ∃ v', RunLe prog (SparsePermutationExtension.time k (n+k) (table a).length
      (PermutationTableInverse.FindPosition.injectionTable i).length)
      ⟨some (.sparse .init), v, phase D (unary node.1)⟩
      ⟨some (.scan .copy), v', phase (update D .candidate (table (candidate a node.2 e h))) (unary
        node.1)⟩ := by
  let i := injection node.2 e h
  let D := update (fieldsState a rad qs node.2) .injection (bitEncode (dummyFill n 0 (packedSlots
    node.2)))
  have agree (o : List Bool) : Agree sparseE (SparsePermutationExtension.boundary a i o)
      (phase (update D .candidate o) (unary node.1)) := by
    intro j
    cases j with
    | entry j => cases j with
      | find z => cases z with
        | order s => cases s with
          | word t | work t => cases t <;> rfl
          | _ => rfl
        | source =>
          simpa [sparseE, mount, sparsePort, st, D, SparsePermutationExtension.boundary,
            SparsePermutationExtension.st, SparsePermutationEntry.st,
              PermutationTableInverse.FindPosition.st, i]
            using injection_code node.2 e h
        | _ => rfl
      | _ => simp [sparseE, mount, sparsePort, st, D, fieldsState, fieldBits,
        SparsePermutationExtension.boundary,
          SparsePermutationExtension.st, SparsePermutationEntry.st]
    | _ => simp [sparseE, mount, sparsePort, st, D, fieldsState, fieldBits,
      SparsePermutationExtension.boundary,
        SparsePermutationExtension.st]
  have h0 : update D .candidate [] = D := by funext j; cases j <;> rfl
  have hi := agree []
  rw [h0] at hi
  obtain ⟨v', T, hr, ha, hf⟩ := SparsePermutationExtension.run_embedded sparseE sparseLabel
    sparseEmbeds
    a i [] v (phase D (unary node.1)) hi
  simp only [List.append_nil] at ha
  have he := resolve sparseE hf (updateFrame sparseE D (unary node.1) .candidate _ ⟨.output,
    rfl⟩) ha
    (agree (table (candidate a node.2 e h)))
  exact ⟨v', he ▸ hr⟩

/- Exact first failing real target, if any, after computing the ambient candidate. -/
lemma scan_run (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (node : PatternNode n k)
    (e : Fin k ↪ Fin n) (h : Compatible node.2 e) (v : Bool) :
    let c := candidate a node.2 e h
    let bad := PermutationPaddedDistanceScan.firstFailing k c qs rad
    let D := update (update (fieldsState a rad qs node.2) .injection
      (bitEncode (dummyFill n 0 (packedSlots node.2)))) .candidate (table c)
    RunLe prog (PermutationPaddedDistanceScan.time n (n+k) (table c).length
      (bitEncode (qs.map PermutationPaddedDistance.values)).length rad)
      ⟨some (.scan .copy), v, phase D (unary node.1)⟩
      ⟨some (if bad.isSome then .fuel else .yes), false,
        phase (update D .failed ((bad.map table).getD [])) (unary node.1)⟩ := by
  let c := candidate a node.2 e h
  let bad := PermutationPaddedDistanceScan.firstFailing k c qs rad
  let D := update (update (fieldsState a rad qs node.2) .injection
    (bitEncode (dummyFill n 0 (packedSlots node.2)))) .candidate (table c)
  let P := PermutationPaddedDistanceScan.inner n k
  let rows := bitEncode (qs.map PermutationPaddedDistance.values)
  have agree (o : List Bool) : Agree scanE (ClosestOuterRowScan.st P rows [] (table c) rad o)
      (phase (update D .failed o) (unary node.1)) := by
    intro j
    cases j with
    | inner z => cases z with
      | wire w => cases w <;> simp [scanE, mount, scanPort, st, D, fieldsState, fieldBits, P,
          PermutationPaddedDistanceScan.inner, ClosestOuterRowScan.st,
            ClosestOuterRowScan.callStacks]
      | _ => rfl
    | _ => simp [scanE, mount, scanPort, st, D, fieldsState, fieldBits, ClosestOuterRowScan.st,
      rows]
  have h0 : update D .failed [] = D := by funext j; cases j <;> rfl
  have hi := agree []
  rw [h0] at hi
  obtain ⟨T, hr, ha, hf⟩ := PermutationPaddedDistanceScan.run_embedded scanE scanLabel k c qs rad v
    (scanEmbeds n k) (phase D (unary node.1)) hi
  have he := resolve scanE hf (updateFrame scanE D (unary node.1) .failed _ ⟨.inner (.wire
    .tested), rfl⟩)
    ha (agree ((bad.map table).getD []))
  rw [he] at hr
  change RunLe prog _ _ ⟨some (scanLabel (if bad.isSome then .firstFail else .all)), false,
    phase (update D .failed ((bad.map table).getD [])) (unary node.1)⟩ at hr
  change RunLe prog _ _ ⟨some (if bad.isSome then .fuel else .yes), false,
    phase (update D .failed ((bad.map table).getD [])) (unary node.1)⟩
  cases hk : bad.isSome <;> simpa [hk, scanLabel] using hr

private lemma noFuel (D : Wire → List Bool) :
    RunLe prog 1 ⟨some .fuel, false, phase D []⟩ ⟨some (.clean false), false, phase D []⟩ :=
  (Run.single rfl).le le_rfl

private lemma spendFuel (D : Wire → List Bool) (r : ℕ) :
    RunLe prog 1 ⟨some .fuel, false, phase D (unary (r+1))⟩
      ⟨some (.support .copy), false, phase D (unary r)⟩ := by
  apply (Run.single ?_).le le_rfl
  apply congrArg (fun s => (⟨some (Lab.support .copy), false, s⟩ : TM2.Cfg _ Lab Bool))
  funext j
  cases j <;> rfl

/- Extract real support in its checked ascending order, preserving the failed row and sizes. -/
lemma support_run (D : Wire → List Bool) (q : Perm (Fin n)) (r : ℕ)
    (hq : D .failed = table q) (hn : D (.field .realSize) = unary n) (hempty : D .choices = []) :
    ∃ v', RunLe prog (PermutationSupportList.time n (table q).length)
      ⟨some (.support .copy), false, phase D (unary r)⟩
      ⟨some (.copy .pattern), v', phase
        (update D .choices (bitEncode (PermutationSupportList.supportValues q))) (unary r)⟩ := by
  have hag (o : List Bool) : Agree supportE (PermutationSupportList.boundary q o)
      (phase (update D .choices o) (unary r)) := by
    intro j
    cases j with
    | order j => cases j with
      | word h | work h => cases h <;> rfl
      | _ => rfl
    | _ => simp [supportE, mount, supportPort, st, PermutationSupportList.boundary,
        PermutationSupportList.st, hq, hn]
  have hzero : update D .choices [] = D := by
    funext w; by_cases h : w = .choices <;> simp [h, hempty, update_of_ne]
  have hi := hag []
  rw [hzero] at hi
  obtain ⟨v', T, hr, ha, hf⟩ := PermutationSupportList.run_embedded supportE supportLabel
    supportEmbeds
    q [] false (phase D (unary r)) hi
  simp only [List.append_nil] at ha
  have he := resolve supportE hf (updateFrame supportE D (unary r) .choices _ ⟨.output, rfl⟩) ha
    (hag (bitEncode (PermutationSupportList.supportValues q)))
  exact ⟨v', he ▸ hr⟩

private lemma frameOne (D : Wire → List Bool) (f : Field) (fuel a : List Bool) (v : Bool) :
    RunLe prog (3 * (D (.field f)).length + 3)
      ⟨some (.copy f), v, st D fuel [] a []⟩
      ⟨some (afterFrame f), false, st D fuel [] ((delimit (D (.field f))).reverse ++ a) []⟩ := by
  let p := D (.field f)
  have h₁ := copy_run (M := prog) (a := K.wire (.field f)) (b := K.payload) (t := K.tmp)
    (first := .copy f) (second := .back f) (next := .emit f) rfl rfl
    (by simp) (by simp) (by decide) (st D fuel [] a []) v rfl
  have e₁ : update (st D fuel [] a []) .payload (p ++ []) = st D fuel p a [] := by
    funext j; cases j <;> simp [st]
  change RunLe prog (2*p.length+2) _ ⟨some (.emit f), false, update (st D fuel [] a []) .payload
    (p ++ [])⟩ at h₁
  rw [e₁] at h₁
  have h₂ := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .emit f) (next := afterFrame f) rfl (by decide) (st D fuel p a []) false
  have e₂ : update (update (st D fuel p a []) .payload []) .acc ((delimit p).reverse ++ a) =
      st D fuel [] ((delimit p).reverse ++ a) [] := by funext j; cases j <;> rfl
  change RunLe prog (p.length+1) _ ⟨some (afterFrame f), false,
    update (update (st D fuel p a []) .payload []) .acc ((delimit p).reverse ++ a)⟩ at h₂
  rw [e₂] at h₂
  exact (h₁.trans h₂).mono (by change _ ≤ 3 * p.length + 3; omega)

inductive Framing : List Field → Lab → Prop
  | done : Framing [] .join
  | cons {f : Field} {fs : List Field} : Framing fs (afterFrame f) → Framing (f::fs) (.copy f)

private lemma contextFraming : Framing contextFields (.copy .pattern) :=
  .cons (.cons (.cons (.cons (.cons (.cons (.cons .done))))))

def contextCost (fs : List Field) (D : Wire → List Bool) : ℕ :=
  (fs.map fun f => 3 * (D (.field f)).length + 3).sum

private lemma frameSchedule {fs : List Field} {l : Lab} (h : Framing fs l)
    (D : Wire → List Bool) (fuel a : List Bool) (v : Bool) :
    ∃ v', RunLe prog (contextCost fs D) ⟨some l, v, st D fuel [] a []⟩
      ⟨some .join, v', st D fuel [] ((fs.flatMap fun f => delimit (D (.field f))).reverse ++
        a) []⟩ := by
  induction h generalizing a v with
  | done => exact ⟨v, ⟨0, le_rfl, rfl⟩⟩
  | @cons f fs _ ih =>
    have hr := frameOne D f fuel a v
    obtain ⟨v', ht⟩ := ih ((delimit (D (.field f))).reverse ++ a) false
    exact ⟨v', by simpa only [contextCost, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.reverse_append, List.append_assoc] using hr.trans ht⟩

/- Rebuild the immutable raw context from the preserved parsed fields. -/
lemma context_run (D : Wire → List Bool) (fuel : List Bool) (v : Bool) (hctx : D .context = []) :
    let ctx := contextFields.flatMap fun f => delimit (D (.field f))
    ∃ v', RunLe prog (contextCost contextFields D + ctx.length + 1)
      ⟨some (.copy .pattern), v, phase D fuel⟩
      ⟨some (.gen AssignmentChildren.start), v', phase (update D .context ctx) fuel⟩ := by
  let ctx := contextFields.flatMap fun f => delimit (D (.field f))
  obtain ⟨v₁, h₁⟩ := frameSchedule contextFraming D fuel [] v
  simp only [List.append_nil] at h₁
  obtain ⟨v', h₂⟩ := move_run (M := prog) (a := K.acc) (b := K.wire .context)
    (self := .join) (next := .gen AssignmentChildren.start) rfl (by decide) (st D fuel []
      ctx.reverse []) v₁
  have he : update (update (st D fuel [] ctx.reverse []) .acc []) (.wire .context) (ctx ++
    D .context) =
      phase (update D .context ctx) fuel := by
    funext j
    cases j with
    | wire w => by_cases hw : w = .context <;> simp [st, hw, hctx, update_of_ne]
    | _ => rfl
  change RunLe prog (ctx.reverse.length + 1) _ ⟨some (.gen AssignmentChildren.start), v',
    update (update (st D fuel [] ctx.reverse []) .acc []) (.wire .context) (ctx.reverse.reverse ++
      D .context)⟩ at h₂
  rw [List.reverse_reverse, List.length_reverse, he] at h₂
  exact ⟨v', by simpa only [ctx, Nat.add_assoc] using h₁.trans h₂⟩

/- Emit the ordered contextual assignment children and leave only the output expanded. -/
lemma gen_run (D : Wire → List Bool) (slots vs : List ℕ) (marker r : ℕ) (ctx : List Bool) (v : Bool)
    (hs : D (.field .slots) = bitEncode slots) (hv : D .choices = bitEncode vs)
    (hm : D (.field .marker) = bitEncode marker) (hc : D .context = ctx) :
    let I : AssignmentChildren.Input := ⟨bitEncode slots, bitEncode vs, bitEncode marker, ctx, r⟩
    let out := DepthFirst.frames (AssignmentChildren.children slots marker vs ctx r)
    ∃ v', RunLe prog (AssignmentChildren.clock (AssignmentChildren.wireSize I) slots.length
      vs.length)
      ⟨some (.gen AssignmentChildren.start), v, phase D (unary r)⟩
      ⟨some (.clean true), v', st D (unary r) [] [] out⟩ := by
  let I : AssignmentChildren.Input := ⟨bitEncode slots, bitEncode vs, bitEncode marker, ctx, r⟩
  let out := DepthFirst.frames (AssignmentChildren.children slots marker vs ctx r)
  have ha (o : List Bool) : Agree genE (AssignmentChildren.initial I o) (st D (unary r) [] [] o)
    := by
    intro j
    cases j with
    | rep j => cases j <;> simp [genE, genKey, st, AssignmentChildren.st,
      CanonicalIndexedReplace.st, I, hs]
    | frame j => cases j <;> simp [genE, genKey, st, AssignmentChildren.st, ClosestChildFrame.st, I]
    | pref j => cases j <;> simp [genE, genKey, st, AssignmentChildren.st, ClosestPrefixFrames.st,
      I, hc]
    | cmp j => cases j <;> rfl
    | _ => simp [genE, genKey, st, AssignmentChildren.st, I, hv, hm]
  obtain ⟨v', T, hr, hf, hT⟩ := AssignmentChildren.run_embedded genE genLabel genEmbeds
    slots vs marker r ctx [] v (phase D (unary r)) (ha [])
  simp only [List.append_nil] at hT
  have he := resolve genE hf (U := st D (unary r) [] [] out) (by
    intro j hj
    cases j with | output => exact (hj (.pref .output) rfl).elim | _ => rfl) hT (ha out)
  exact ⟨v', he ▸ hr⟩

def cleanupBound (D : Wire → List Bool) (fuel : List Bool) : ℕ :=
  max fuel.length (Finset.univ.sup fun w => (D w).length)

private lemma clean_run_exact (D : Wire → List Bool) (fuel out : List Bool) (ok v : Bool) :
    RunLe prog (cleanupBound D fuel + 1) ⟨some (.clean ok), v, st D fuel [] [] out⟩
      ⟨some (if ok then .children else .skip), false, update (fun _ => []) .output out⟩ := by
  have hk (w : Wire) : K.wire w ∈ cleanup := by
    cases w with
    | field f => cases f <;> decide
    | _ => decide
  have hin (j : K) (h : j ∈ cleanup) : (st D fuel [] [] out j).length ≤ cleanupBound D fuel := by
    cases j with
    | input => exact le_max_left ..
    | wire w =>
      exact (Finset.le_sup (f := fun j => (D j).length) (Finset.mem_univ w)).trans (le_max_right ..)
    | _ => simp [cleanup, contextFields] at h
  have h := MetaMathlibExt.TM2Program.clean_run (M := prog) (ks := cleanup)
    (self := .clean ok) (next := if ok then .children else .skip) rfl (by decide)
    (cleanupBound D fuel) v (st D fuel [] [] out) hin
  have he : (fun j => if j ∈ cleanup then [] else st D fuel [] [] out j) = update (fun _ =>
    []) .output out := by
    funext j
    cases j with
    | wire w => simp [hk w]
    | input => rfl
    | _ => rfl
  exact he ▸ h

/- A concrete uniform local component shared by the swap and block-interchange searches. -/
noncomputable def component : DepthFirst.Component K Lab where
  prog := prog
  input := .input
  output := .output
  start := entry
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
  mem_ks j := by simp

/- Wire image of the exact typed classifier, including the ordered expansion. -/
def outcome (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (node : PatternNode n k) :
    DepthFirst.Outcome :=
  DepthFirst.Typed.encodeOutcome (wireNode a rad qs) (patternClassify a rad qs node)

private lemma entry_eq (bits : List Bool) : phase (fun _ => []) bits = update (fun _ => []) .input
  bits := by
  funext j
  cases j <;> rfl

private lemma output_nil : update (fun _ : K => ([] : List Bool)) .output [] = fun _ => [] := by
  funext j
  cases j <;> rfl

private lemma runYes {L : ℕ} {bits : List Bool} {v : Bool} {S : K → List Bool}
    (hr : RunLe prog L ⟨some entry, false, phase (fun _ => []) bits⟩ ⟨some .yes, v, S⟩) :
    component.LocalRun L bits .yes := by
  exact ⟨v, S, by simpa only [component, DepthFirst.Component.exit, entry_eq] using hr, trivial⟩

private lemma runSkip {L : ℕ} {bits : List Bool} {v : Bool} {D : Wire → List Bool} {fuel : List
  Bool}
    (hr : RunLe prog L ⟨some entry, false, phase (fun _ => []) bits⟩
      ⟨some (.clean false), v, phase D fuel⟩) :
    component.LocalRun (L + (cleanupBound D fuel + 1)) bits .skip := by
  refine ⟨false, fun _ => [], ?_, rfl⟩
  have hc := clean_run_exact D fuel [] false v
  rw [output_nil] at hc
  simpa only [component, DepthFirst.Component.exit, entry_eq, Bool.false_eq_true, ite_false] using
    hr.trans hc

private lemma runChildren {L : ℕ} {bits : List Bool} {v : Bool} {D : Wire → List Bool}
    {fuel : List Bool} {cs : List (List Bool)}
    (hr : RunLe prog L ⟨some entry, false, phase (fun _ => []) bits⟩
      ⟨some (.clean true), v, st D fuel [] [] (DepthFirst.frames cs)⟩) :
    component.LocalRun (L + (cleanupBound D fuel + 1)) bits (.children cs) := by
  refine ⟨false, update (fun _ => []) .output (DepthFirst.frames cs), ?_, rfl⟩
  simpa only [component, DepthFirst.Component.exit, entry_eq, ite_true] using
    hr.trans (clean_run_exact D fuel (DepthFirst.frames cs) true v)

def expansionState (D : Wire → List Bool) (q : Perm (Fin n)) (ctx : List Bool) : Wire → List Bool :=
  update (update D .choices (bitEncode (PermutationSupportList.supportValues q))) .context ctx

def expansionTime (D : Wire → List Bool) (q : Perm (Fin n)) (slots : List ℕ)
    (ctx : List Bool) (r : ℕ) : ℕ :=
  let vs := AssignmentChildren.supportValues (extendTarget q : Perm (Fin n ⊕ Fin slots.length))
  let I : AssignmentChildren.Input := ⟨bitEncode slots, bitEncode vs, bitEncode n, ctx, r⟩
  1 + PermutationSupportList.time n (table q).length +
    (contextCost contextFields (update D .choices (bitEncode (PermutationSupportList.supportValues
      q))) + ctx.length + 1) +
    AssignmentChildren.clock (AssignmentChildren.wireSize I) slots.length vs.length

/- From a failed real row and positive fuel, form all typed children with the original context. -/
lemma run_expansion_exact (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (p : Partial n k)
    (q : Perm (Fin n)) (r : ℕ) (D : Wire → List Bool)
    (hD : ∀ f, D (.field f) = fieldBits a rad qs p f)
    (hq : D .failed = table q) (hch : D .choices = []) (hc : D .context = []) :
    let cs := ((realChoices p (extendTarget q)).map (fun z => (r, update p z.1 (some z.2)))).map
      (wireNode a rad qs)
    let ctx := context a rad qs
    ∃ v, RunLe prog (expansionTime D q (packedSlots p) ctx r)
      ⟨some .fuel, false, phase D (unary (r+1))⟩
      ⟨some (.clean true), v, st (expansionState D q ctx) (unary r) [] [] (DepthFirst.frames cs)⟩
        := by
  let labels := PermutationSupportList.supportValues q
  let D₁ := update D .choices (bitEncode labels)
  let D₂ := update D₁ .context (context a rad qs)
  have hCtx : (contextFields.flatMap fun f => delimit (D₁ (.field f))) = context a rad qs := by
    rw [context_eq_fields a rad qs p]
    apply List.flatMap_congr
    intro f _
    congr 1
    exact hD f
  have h₀ := spendFuel D r
  obtain ⟨v₁, h₁⟩ := support_run D q r hq (hD .realSize) hch
  obtain ⟨v₂, h₂⟩ := context_run D₁ (unary r) v₁ (by simpa only [D₁, update_of_ne (show
    Wire.context ≠ .choices by decide)] using hc)
  rw [hCtx] at h₂
  obtain ⟨v₃, h₃⟩ := gen_run D₂ (packedSlots p) labels n r (context a rad qs) v₂
    (hD .slots) (by simp [D₂, D₁]) (hD .marker) (by simp [D₂])
  rw [show labels = AssignmentChildren.supportValues (extendTarget q : Perm (Fin n ⊕ Fin k))
    from (supportValues_extended q).symm, AssignmentChildren.children_packedSlots] at h₃
  simp only [wireNode, List.map_map, Function.comp_def]
  have hw := ((h₀.trans h₁).trans h₂).trans h₃
  exact ⟨v₃, by simpa only [expansionState, expansionTime, supportValues_extended] using hw⟩

/- Existential convenience form of the exact ordered expansion run. -/
lemma run_expansion (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (p : Partial n k)
    (q : Perm (Fin n)) (r : ℕ) (D : Wire → List Bool)
    (hD : ∀ f, D (.field f) = fieldBits a rad qs p f)
    (hq : D .failed = table q) (hch : D .choices = []) (hc : D .context = []) :
    let cs := ((realChoices p (extendTarget q)).map (fun z => (r, update p z.1 (some z.2)))).map
      (wireNode a rad qs)
    ∃ L v D', RunLe prog L ⟨some .fuel, false, phase D (unary (r+1))⟩
      ⟨some (.clean true), v, st D' (unary r) [] [] (DepthFirst.frames cs)⟩ := by
  obtain ⟨v, h⟩ := run_expansion_exact a rad qs p q r D hD hq hch hc
  exact ⟨_, v, _, h⟩

set_option maxRecDepth 2048 in
/- Actual local TM2 run, with the precise typed outcome and exact host cleanup contract.
Each branch uses the sum of the concrete phase clocks in this proof. -/
theorem local_run (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) (node : PatternNode n k) :
    ∃ L, component.LocalRun L (wireNode a rad qs node) (outcome a rad qs node) := by
  obtain ⟨fuel, p⟩ := node
  let D := fieldsState a rad qs p
  obtain ⟨v₁, h₁⟩ := parse_run a rad qs (fuel,p) false
  obtain ⟨v₂, h₂⟩ := gap_run a rad qs (fuel,p) v₁
  by_cases hg : (fillIncreasing n (partialValues p) 0).isSome = true
  · have htest : ClosestGapCheck.test n (packedSlots p) 0 = true := (gap_eq p).trans hg
    obtain ⟨e, he⟩ := (gap_test_packedSlots p).mp htest
    let c := candidate a p e.toEmbedding he
    obtain ⟨v₃, h₃⟩ := dummy_run a rad qs (fuel,p) v₂
    obtain ⟨v₄, h₄⟩ := sparse_run a rad qs (fuel,p) e.toEmbedding he v₃
    have h₅ := scan_run a rad qs (fuel,p) e.toEmbedding he v₄
    have h₂' : RunLe prog (ClosestGapCheck.time n (packedSlots p))
        ⟨some (.gap .copy), v₁, phase D (unary fuel)⟩
        ⟨some (.dummy .copyRows), v₂, phase D (unary fuel)⟩ := by simpa only [hg, ite_true] using h₂
    have hprefix := ((((h₁.trans h₂').trans h₃).trans h₄).trans h₅)
    have hfind := firstFailing_eq_find a p e.toEmbedding he qs rad
    cases hb : PermutationPaddedDistanceScan.firstFailing k c qs rad with
    | none =>
      simp only [outcome, patternClassify, hg, ite_true, hfind, c, hb, Option.map_none,
        DepthFirst.Typed.encodeOutcome]
      have hN : PermutationPaddedDistanceScan.firstFailing k (candidate a p e.toEmbedding he) qs
        rad = none := hb
      simp only [hN, Option.isSome_none, Bool.false_eq_true, ite_false] at hprefix
      exact ⟨_, runYes hprefix⟩
    | some q =>
      have hQ : PermutationPaddedDistanceScan.firstFailing k (candidate a p e.toEmbedding he) qs
        rad = some q := hb
      simp only [hQ, Option.isSome_some, ite_true, Option.map_some, Option.getD_some] at hprefix
      let DF := update (update (update D .injection (bitEncode (dummyFill n 0 (packedSlots p))))
        .candidate (table c)) .failed (table q)
      cases fuel with
      | zero =>
        simp only [outcome, patternClassify, hg, ite_true, hfind, hQ, Option.map_some,
          DepthFirst.Typed.encodeOutcome]
        exact ⟨_, runSkip (hprefix.trans (noFuel DF))⟩
      | succ r =>
        simp only [outcome, patternClassify, hg, ite_true, hfind, hQ, Option.map_some,
          DepthFirst.Typed.encodeOutcome]
        obtain ⟨L, v, D', htail⟩ := run_expansion a rad qs p q r DF (by intro f; rfl) rfl rfl rfl
        exact ⟨_, runChildren (hprefix.trans htail)⟩
  · simp only [outcome, patternClassify, hg, DepthFirst.Typed.encodeOutcome]
    have h₂' : RunLe prog (ClosestGapCheck.time n (packedSlots p))
        ⟨some (.gap .copy), v₁, phase D (unary fuel)⟩
        ⟨some (.clean false), v₂, phase D (unary fuel)⟩ := by simpa only [hg, Bool.false_eq_true,
          ite_false] using h₂
    exact ⟨_, runSkip (h₁.trans h₂')⟩

def Bounded (A : ℕ) (D : Wire → List Bool) : Prop := ∀ w, (D w).length ≤ A

private lemma bounded_update {A : ℕ} {D : Wire → List Bool} (h : Bounded A D)
    (w : Wire) {x : List Bool} (hx : x.length ≤ A) : Bounded A (update D w x) := by
  intro j
  by_cases he : j = w <;> simp [he, update_of_ne, hx, h j]

private lemma cleanupBound_le {A : ℕ} {D : Wire → List Bool} {f : List Bool}
    (h : Bounded A D) (hf : f.length ≤ A) : cleanupBound D f ≤ A :=
  max_le hf (Finset.sup_le fun j _ => h j)

private lemma sum_map_le {X : Type} (xs : List X) (p : X → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, p x ≤ b) : (xs.map p).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul xs.length b]
    omega

def baseClock (A : ℕ) : ℕ :=
  8*(2*A+2) + gapClock A + dummyClock A + sparseClock A + scanClock A

def expandClock (A : ℕ) : ℕ :=
  1 + supportClock A + (7*(3*A+3)+A+1) + genClock A

private lemma bounded_expansion (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (p : Partial n k) (q : Perm (Fin n)) (r : ℕ) (D : Wire → List Bool)
    (hr : r ≤ k) (hD : Bounded (tapeBound (wireSize a rad qs)) D) :
    let A := tapeBound (wireSize a rad qs)
    expansionTime D q (packedSlots p) (context a rad qs) r ≤ expandClock A ∧
      Bounded A (expansionState D q (context a rad qs)) := by
  let A := tapeBound (wireSize a rad qs)
  let vs := PermutationSupportList.supportValues q
  let DS := update D .choices (bitEncode vs)
  have hA : 1 ≤ A := tape_pos _
  have hWA : wireSize a rad qs ≤ A := base_le_tape _
  obtain ⟨hn, hk, _, hnsize, _⟩ := type_sizes_le a rad qs
  have hv := support_length_le a rad qs q
  have hb : Bounded A DS := bounded_update hD .choices hv
  have hc := context_length_le a rad qs
  refine ⟨?_, bounded_update hb .context hc⟩
  have ht : contextCost contextFields DS ≤ 7*(3*A+3) := by
    exact sum_map_le contextFields (fun f => 3*(DS (.field f)).length+3) (3*A+3) (by
      intro f _; have h := hb (.field f); omega)
  have hs := field_length_le a rad qs p .slots
  change (bitEncode (packedSlots p)).length ≤ A at hs
  have hi : (packedSlots p).length ≤ A := by
    simpa only [packedSlots, List.length_ofFn] using hk.trans hWA
  have hm : (bitEncode n).length ≤ A := by
    simpa only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] using hnsize.trans hWA
  let I : AssignmentChildren.Input := ⟨bitEncode (packedSlots p), bitEncode vs, bitEncode n,
    context a rad qs, r⟩
  have hg := generator_time_le I (packedSlots p).length vs.length A hA hs hv hm hc
    (hr.trans (hk.trans hWA)) hi ((support_count_le q).trans (hn.trans hWA))
  have hsup := support_time_le (hn.trans hWA) (real_table_le a rad qs q)
  unfold expansionTime expandClock
  simp only [supportValues_extended]
  change 1 + PermutationSupportList.time n (table q).length +
    (contextCost contextFields DS + (context a rad qs).length + 1) +
    AssignmentChildren.clock (AssignmentChildren.wireSize I) (packedSlots p).length vs.length ≤ _
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hsup 1) (by omega)) hg

private lemma local_mono {a b : ℕ} {bits : List Bool} {o : DepthFirst.Outcome}
    (h : component.LocalRun a bits o) (hab : a ≤ b) : component.LocalRun b bits o := by
  obtain ⟨v, S, hr, hS⟩ := h
  exact ⟨v, S, hr.mono hab, hS⟩

set_option maxRecDepth 2048 in
/- A single polynomial clock for every reachable packed-slot node in the fixed context. -/
theorem local_run_uniform (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (node : PatternNode n k) (hFuel : node.1 ≤ k) :
    component.LocalRun (localClock (tapeBound (wireSize a rad qs)))
      (wireNode a rad qs node) (outcome a rad qs node) := by
  obtain ⟨fuel, p⟩ := node
  let A := tapeBound (wireSize a rad qs)
  let D := fieldsState a rad qs p
  have hWA : wireSize a rad qs ≤ A := base_le_tape _
  obtain ⟨hn, hk, hnk, hns, hrad⟩ := type_sizes_le a rad qs
  have hslots := field_length_le a rad qs p .slots
  change (bitEncode (packedSlots p)).length ≤ A at hslots
  have hcount : (packedSlots p).length ≤ A := by
    simpa only [packedSlots, List.length_ofFn] using hk.trans hWA
  have hf : fuel ≤ A := hFuel.trans (hk.trans hWA)
  have hD : Bounded A D := by
    intro j
    cases j with | field f => exact field_length_le a rad qs p f | _ => exact Nat.zero_le _
  obtain ⟨v₁, h₁⟩ := parse_run a rad qs (fuel,p) false
  have hp : parseTime (contextFields ++ [Field.slots]) (fieldBits a rad qs p) ≤ 8*(2*A+2) :=
    sum_map_le _ _ _ (by intro j _; have h := field_length_le a rad qs p j; omega)
  obtain ⟨v₂, h₂⟩ := gap_run a rad qs (fuel,p) v₁
  have hgClock := gap_time_le n (packedSlots p) A (hns.trans hWA) hslots hcount
  by_cases hg : (fillIncreasing n (partialValues p) 0).isSome = true
  · have htest : ClosestGapCheck.test n (packedSlots p) 0 = true := (gap_eq p).trans hg
    obtain ⟨e, he⟩ := (gap_test_packedSlots p).mp htest
    let i := injection p e.toEmbedding he
    let c := candidate a p e.toEmbedding he
    let DJ := update D .injection (bitEncode (dummyFill n 0 (packedSlots p)))
    let DC := update DJ .candidate (table c)
    have hDJ : Bounded A DJ := bounded_update hD .injection (by
      rw [injection_code p e.toEmbedding he]; exact injection_length_le a rad qs i)
    have hDC : Bounded A DC := bounded_update hDJ .candidate (ambient_table_le a rad qs c)
    obtain ⟨v₃, h₃⟩ := dummy_run a rad qs (fuel,p) v₂
    obtain ⟨v₄, h₄⟩ := sparse_run a rad qs (fuel,p) e.toEmbedding he v₃
    have h₅ := scan_run a rad qs (fuel,p) e.toEmbedding he v₄
    have h₂' : RunLe prog (ClosestGapCheck.time n (packedSlots p))
        ⟨some (.gap .copy), v₁, phase D (unary fuel)⟩
        ⟨some (.dummy .copyRows), v₂, phase D (unary fuel)⟩ := by simpa only [hg, ite_true] using h₂
    have hdClock := dummy_time_le n (packedSlots p) A (hn.trans hWA) (hns.trans hWA) hslots hcount
    have htClock := field_length_le a rad qs p .pattern
    have hrows := field_length_le a rad qs p .targets
    have hsClock := sparse_time_le (hk.trans hWA) (hnk.trans hWA) htClock (injection_length_le a
      rad qs i)
    have hscanClock := scan_time_le (hn.trans hWA) (hnk.trans hWA) (ambient_table_le a rad qs c)
      hrows (hrad.trans hWA)
    have hprefix := (((((h₁.trans h₂').trans h₃).trans h₄).trans h₅)).mono (B' := baseClock A)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp hgClock) hdClock)
        hsClock) hscanClock)
    have hfind := firstFailing_eq_find a p e.toEmbedding he qs rad
    cases hb : PermutationPaddedDistanceScan.firstFailing k c qs rad with
    | none =>
      simp only [outcome, patternClassify, hg, ite_true, hfind, c, hb, Option.map_none,
        DepthFirst.Typed.encodeOutcome]
      have hN : PermutationPaddedDistanceScan.firstFailing k (candidate a p e.toEmbedding he) qs
        rad = none := hb
      simp only [hN, Option.isSome_none, Bool.false_eq_true, ite_false] at hprefix
      exact local_mono (runYes hprefix) (by
        change baseClock A ≤ localClock A
        unfold baseClock localClock
        omega)
    | some q =>
      have hQ : PermutationPaddedDistanceScan.firstFailing k (candidate a p e.toEmbedding he) qs
        rad = some q := hb
      simp only [hQ, Option.isSome_some, ite_true, Option.map_some, Option.getD_some] at hprefix
      let DF := update DC .failed (table q)
      have hDF : Bounded A DF := bounded_update hDC .failed (real_table_le a rad qs q)
      cases fuel with
      | zero =>
        simp only [outcome, patternClassify, hg, ite_true, hfind, hQ, Option.map_some,
          DepthFirst.Typed.encodeOutcome]
        have hclean := cleanupBound_le (f := []) hDF (Nat.zero_le _)
        refine local_mono (runSkip (hprefix.trans (noFuel DF))) ?_
        change baseClock A + 1 + (cleanupBound DF [] + 1) ≤ localClock A
        unfold baseClock localClock
        omega
      | succ r =>
        simp only [outcome, patternClassify, hg, ite_true, hfind, hQ, Option.map_some,
          DepthFirst.Typed.encodeOutcome]
        obtain ⟨v, htail⟩ := run_expansion_exact a rad qs p q r DF (by intro f; rfl) rfl rfl rfl
        obtain ⟨hbound, hafter⟩ := bounded_expansion a rad qs p q r DF (by omega) hDF
        have hcl := cleanupBound_le (f := unary r) hafter (by simpa [unary] using (show r ≤
          A by omega))
        refine local_mono (runChildren (hprefix.trans (htail.mono hbound))) ?_
        change baseClock A + expandClock A + (cleanupBound (expansionState DF q (context a rad
          qs)) (unary r) + 1) ≤
          localClock A
        unfold baseClock expandClock localClock
        omega
  · simp only [outcome, patternClassify, hg, DepthFirst.Typed.encodeOutcome]
    have h₂' : RunLe prog (ClosestGapCheck.time n (packedSlots p))
        ⟨some (.gap .copy), v₁, phase D (unary fuel)⟩
        ⟨some (.clean false), v₂, phase D (unary fuel)⟩ := by simpa only [hg, Bool.false_eq_true,
          ite_false] using h₂
    have hcl := cleanupBound_le (f := unary fuel) hD (by simpa [unary] using hf)
    refine local_mono (runSkip ((h₁.mono hp).trans (h₂'.mono hgClock))) ?_
    change 8 * (2*A+2) + gapClock A + (cleanupBound D (unary fuel)+1) ≤ localClock A
    unfold localClock
    omega

end Cslib.Complexity.ClosestPartialLabels
