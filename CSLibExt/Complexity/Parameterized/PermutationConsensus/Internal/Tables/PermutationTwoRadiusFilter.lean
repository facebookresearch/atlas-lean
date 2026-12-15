/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationPaddedDistanceScan
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationPatternShape
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # First-failure prefilter at twice the unary radius -/

namespace Cslib.Complexity.PermutationTwoRadiusFilter

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (moveCount)
open PermutationOrbitMinimum (table unary)
open PermutationPaddedDistance (values accepts)
open PermutationPatternShape.Wiring

/- All real targets lie within twice the input radius of the identity. -/
noncomputable def passes {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) : Bool :=
  qs.all fun q => decide (moveCount q ≤ 2 * rad)

private theorem padded_zero {n : ℕ} (q : Equiv.Perm (Fin n)) :
    PermutationFixedPadding.padded q 0 = q := by
  apply Equiv.ext
  intro i
  exact Equiv.Perm.viaEmbedding_apply q (Fin.castAddEmb 0) i

/- At padding zero, using the identity as candidate gives the target's own move count. -/
theorem identity_accepts {n : ℕ} (q : Equiv.Perm (Fin n)) (r : ℕ) :
    accepts 0 (Equiv.refl (Fin n)) q r = decide (moveCount q ≤ r) := by
  unfold accepts PermutationRelativeDistance.distance
  rw [padded_zero]
  change decide (moveCount (1⁻¹ * q) ≤ r) = _
  simp

private theorem failure_isSome {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) :
    (PermutationPaddedDistanceScan.firstFailing 0 (Equiv.refl (Fin n)) qs (2 * rad)).isSome =
      !(passes qs rad) := by
  unfold PermutationPaddedDistanceScan.firstFailing
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hp : passes (q :: qs) rad = (decide (moveCount q ≤ 2 * rad) && passes qs rad) := rfl
    rw [List.find?_cons, hp, identity_accepts]
    cases decide (moveCount q ≤ 2 * rad)
    · rfl
    · exact ih

/- Runtime scanner settings do not depend on a degree or on the proof-only specifications.
Its correctness is supplied using the canonical `inner n 0` contract. -/
def runtimeInner : ClosestOuterRowScan.Inner PermutationPaddedDistance.K
    PermutationPaddedDistance.Lab where
  candidate := .wire .candidate
  tested := .wire .tested
  budget := .wire .radius
  xy := by decide
  xd := by decide
  yd := by decide
  entry := .measure false
  exit := .done
  initial := false
  exit_injective := fun _ _ h => PermutationPaddedDistance.Lab.done.inj h
  prog := PermutationPaddedDistance.prog true
  halt_exit _ := rfl
  Domain _ _ _ := False
  radius _ _ _ := false
  cost _ _ _ := 0
  runs _ _ _ h := h.elim

/- The checked degree-specialized scan has exactly this degree-independent transition program. -/
theorem scan_prog_eq (n : ℕ) :
    ClosestOuterRowScan.prog (PermutationPaddedDistanceScan.inner n 0) =
      ClosestOuterRowScan.prog runtimeInner := rfl

/- Original radius, copy buffer, and the two checked components' workspaces. -/
inductive K | radius | temp | identity (k : PermutationIdentityTable.K)
  | scan (k : ClosestOuterRowScan.K PermutationPaddedDistance.K)
  deriving DecidableEq, Fintype

/- Verdict labels can be redirected by a larger host. -/
inductive Lab | identity (l : PermutationIdentityTable.Lab) | copy (second : Bool)
  | restore (second : Bool) | scan (l : ClosestOuterRowScan.Lab PermutationPaddedDistance.Lab)
  | clean (pass : Bool) | done (pass : Bool)
  deriving DecidableEq, Fintype

/- The original nested family is preserved on this tape. -/
abbrev familyStack : K := .scan .rows

/- Original degree, preserved in the identity component. -/
abbrev degreeStack : K := .identity .degree

/- The extra unary tape, retained only in the `keep` variant. -/
abbrev doubledRadius : K := .scan (.inner (.wire .radius))

abbrev candidate : K := .scan (.inner (.wire .candidate))
abbrev failed : K := .scan (.inner (.wire .tested))

def idEmb : SEmb (fun _ : PermutationIdentityTable.K => Bool) (fun _ : K => Bool) :=
  rekey (base .identity (fun _ _ => K.identity.inj)) .output candidate (by intro; simp [base])

def scanEmb : SEmb (fun _ : ClosestOuterRowScan.K PermutationPaddedDistance.K => Bool)
    (fun _ : K => Bool) := base .scan (fun _ _ => K.scan.inj)

def idLabel : PermutationIdentityTable.Lab → Lab
  | .done => .copy false
  | l => .identity l

def scanLabel : ClosestOuterRowScan.Lab PermutationPaddedDistance.Lab → Lab
  | .all => .clean true
  | .firstFail => .clean false
  | l => .scan l

def afterCopy (second : Bool) : Lab := if second then .scan .copy else .copy true

def cleanKeys (keep : Bool) : List K :=
  if keep then [candidate, failed] else [candidate, failed, doubledRadius]

/- The uniform machine builds identity, doubles the unary radius, and uses the early-exit scan. -/
def prog (keep : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .identity l => mapS idEmb idLabel (PermutationIdentityTable.prog l)
  | .copy b => moveB .radius .temp some id (.copy b) (.restore b)
  | .restore b => splitB .temp .radius doubledRadius some id id (.restore b) (afterCopy b)
  | .scan l => mapS scanEmb scanLabel (ClosestOuterRowScan.prog runtimeInner l)
  | .clean b => cleanS (cleanKeys keep) (.clean b) (.done b)
  | .done _ => .halt

private theorem embeds_id (keep : Bool) :
    Embeds idEmb idLabel PermutationIdentityTable.prog (prog keep) := by
  intro l
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | copyKey | restoreKey | emit | inc | back | clearKey | flush =>
    exact .inl rfl

private theorem embeds_scan (keep : Bool) (n : ℕ) :
    Embeds scanEmb scanLabel (ClosestOuterRowScan.prog (PermutationPaddedDistanceScan.inner n 0))
      (prog keep) := by
  rw [scan_prog_eq]
  intro l
  cases l with
  | all | firstFail => exact .inr rfl
  | copy | restore | loop | split | enter | inner | clearY | clearScan => exact .inl rfl

/- Exact workspace at boundaries; the per-target scan has either no tested row or one failure. -/
def st (rows : List Bool) (n rad d : ℕ) (identity tested : List Bool) : K → List Bool
  | .radius => unary rad
  | .temp => []
  | .identity j => PermutationIdentityTable.boundary n [] j
  | .scan j => ClosestOuterRowScan.st runtimeInner rows [] identity d tested j

/- Initial layout: the family, unary degree, and original unary radius. -/
def boundary (rows : List Bool) (n rad : ℕ) : K → List Bool := st rows n rad 0 [] []

/- At return, only the original inputs and (optionally) the doubled radius are live. -/
def result (keep : Bool) (rows : List Bool) (n rad : ℕ) : K → List Bool :=
  st rows n rad (if keep then 2 * rad else 0) [] []

private theorem put_id (rows : List Bool) (n rad d : ℕ) (a b t : List Bool) :
    update (st rows n rad d a t) candidate b = st rows n rad d b t := by
  funext j
  cases j with
  | scan j => cases j with
    | inner k => by_cases h : k = .wire .candidate <;>
        simp [st, ClosestOuterRowScan.st, ClosestOuterRowScan.callStacks, runtimeInner, h]
    | rows | scan | copyTmp | splitTmp => rfl
  | radius | temp | identity => rfl

private theorem put_radius (rows : List Bool) (n rad d e : ℕ) (a t : List Bool) :
    update (st rows n rad d a t) doubledRadius (unary e) = st rows n rad e a t := by
  funext j
  cases j with
  | scan j => cases j with
    | inner k => by_cases h : k = .wire .radius <;>
        simp [st, ClosestOuterRowScan.st, ClosestOuterRowScan.callStacks, runtimeInner, h]
    | rows | scan | copyTmp | splitTmp => rfl
  | radius | temp | identity => rfl

private theorem agree_id (rows : List Bool) (n rad : ℕ) (x : List Bool) :
    Agree idEmb (PermutationIdentityTable.boundary n x) (st rows n rad 0 x []) := by
  intro j
  cases j <;> simp [idEmb, rekey, base, st, PermutationIdentityTable.boundary,
    PermutationIdentityTable.st, ClosestOuterRowScan.st, ClosestOuterRowScan.callStacks,
    runtimeInner]

private theorem id_run (keep : Bool) (rows : List Bool) (n rad : ℕ) (v : Bool) :
    ∃ w, RunLe (prog keep) (PermutationIdentityTable.time n)
      ⟨some (.identity .init), v, boundary rows n rad⟩
      ⟨some (.copy false), w, st rows n rad 0 (table (Equiv.refl (Fin n))) []⟩ := by
  obtain ⟨w, hr⟩ := PermutationIdentityTable.run n v
  have hf : Frame idEmb (st rows n rad 0 [] [])
      (st rows n rad 0 (table (Equiv.refl (Fin n))) []) := by
    rw [← put_id rows n rad 0 [] (table (Equiv.refl (Fin n))) []]
    exact Frame.update (E := idEmb) _ .output _
  exact ⟨w, ClosestValidityTools.embed_to (embeds_id keep) hr
    (agree_id rows n rad []) (agree_id rows n rad _) hf⟩

private theorem copy_run (keep second : Bool) (rows a : List Bool) (n rad d : ℕ) (v : Bool) :
    RunLe (prog keep) (2 * rad + 2) ⟨some (.copy second), v, st rows n rad d a []⟩
      ⟨some (afterCopy second), false, st rows n rad (rad + d) a []⟩ := by
  let S := st rows n rad d a []
  have hr := ClosestValidityTools.copy_run (M := prog keep) (a := .radius)
    (b := doubledRadius) (t := .temp) (first := .copy second) (second := .restore second)
    (next := afterCopy second) rfl rfl (by decide) (by decide) (by decide) S v rfl
  have hLen : (S .radius).length = rad := List.length_replicate
  have hw : S .radius ++ S doubledRadius = unary (rad + d) := (List.replicate_add _ _ _).symm
  rwa [hLen, hw, put_radius] at hr

/- The canonical nested target input. -/
def family {n : ℕ} (qs : List (Equiv.Perm (Fin n))) : List Bool := bitEncode (qs.map values)

private theorem scan_run {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) (keep : Bool) :
    let rows := family qs
    let a := Equiv.refl (Fin n)
    let bad := PermutationPaddedDistanceScan.firstFailing 0 a qs (2 * rad)
    RunLe (prog keep)
      (PermutationPaddedDistanceScan.time n n (table a).length rows.length (2 * rad))
      ⟨some (.scan .copy), false, st rows n rad (2 * rad) (table a) []⟩
      ⟨some (.clean (passes qs rad)), false,
        st rows n rad (2 * rad) (table a) ((bad.map table).getD [])⟩ := by
  let rows := family qs
  let a := Equiv.refl (Fin n)
  let bad := PermutationPaddedDistanceScan.firstFailing 0 a qs (2 * rad)
  let S := st rows n rad (2 * rad) (table a) []
  let T := st rows n rad (2 * rad) (table a) ((bad.map table).getD [])
  have hr := PermutationPaddedDistanceScan.run 0 a qs (2 * rad) false
  have hS : Agree scanEmb
      (ClosestOuterRowScan.initial (PermutationPaddedDistanceScan.inner n 0)
        rows (table a) (2 * rad))
      S := fun _ => (List.map_id _).symm
  have hT : Agree scanEmb (ClosestOuterRowScan.st (PermutationPaddedDistanceScan.inner n 0)
      rows [] (table a) (2 * rad) ((bad.map table).getD [])) T := fun _ => (List.map_id _).symm
  have hf : Frame scanEmb S T := by
    intro j hj
    cases j with
    | scan k => exact False.elim (hj k rfl)
    | identity | radius | temp => rfl
  have he : scanLabel (if bad.isSome then .firstFail else .all) = .clean (passes qs rad) := by
    rw [show bad.isSome = !(passes qs rad) from failure_isSome qs rad]
    cases passes qs rad <;> rfl
  have h := ClosestValidityTools.embed_to (embeds_scan keep n) hr hS hT hf
  rw [he] at h
  exact h

private theorem cleanup_run (keep b : Bool) (rows a bad : List Bool) (n rad B : ℕ)
    (ha : a.length ≤ B) (hb : bad.length ≤ B) :
    RunLe (prog keep) (B + 2 * rad + 1)
      ⟨some (.clean b), false, st rows n rad (2 * rad) a bad⟩
      ⟨some (.done b), false, result keep rows n rad⟩ := by
  let S := st rows n rad (2 * rad) a bad
  have hLen : (S doubledRadius).length = 2 * rad := List.length_replicate
  have h := clean_run (M := prog keep) (self := .clean b) (next := .done b)
    rfl (by cases keep <;> decide) (B + 2 * rad) false S (by
      intro j hj
      cases keep
      · simp only [cleanKeys, Bool.false_eq_true, ite_false, List.mem_cons,
          List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · change a.length ≤ _; omega
        · change bad.length ≤ _; omega
        · rw [hLen]; omega
      · simp only [cleanKeys, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · change a.length ≤ _; omega
        · change bad.length ≤ _; omega)
  have hS : (fun j => if j ∈ cleanKeys keep then [] else S j) = result keep rows n rad := by
    funext j
    cases keep <;> cases j with
    | scan i => cases i with
      | inner k => cases k with
        | wire k => cases k <;> rfl
        | temp | count | pad | dist => rfl
      | rows | scan | copyTmp | splitTmp => rfl
    | radius | temp | identity => rfl
  rwa [hS] at h

/- Bound in degree, physical nested-table length, and unary radius. -/
def time (n rowsBits rad : ℕ) : ℕ :=
  let B := n * (2 * n + 1)
  PermutationIdentityTable.time n + (4 * rad + 4) +
    PermutationPaddedDistanceScan.time n n B rowsBits (2 * rad) + (B + 2 * rad + 1)

private theorem scan_cost (n L A B d : ℕ) (h : A ≤ B) :
    PermutationPaddedDistanceScan.time n n A L d ≤
      PermutationPaddedDistanceScan.time n n B L d := by
  have h' : PermutationPaddedDistance.time n n A L d ≤
      PermutationPaddedDistance.time n n B L d := by
    simp only [PermutationPaddedDistance.time, PermutationPaddedDistance.sizedTime,
      PermutationRelativeDistance.time, PermutationTableInverse.time,
      PermutationTableInverse.roundTime, PermutationTableInverse.FindPosition.time]
    let R := PermutationTableInverse.FindPosition.roundTime n
    have hh := Nat.mul_le_mul_left n
      (show 3 * A + n * R + n + 3 + 3 * n + 4 ≤ 3 * B + n * R + n + 3 + 3 * n + 4 by omega)
    dsimp only [R] at hh
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right L h') _

/- Uniform actual filter run, with optional preservation of the extra doubled-radius tape. -/
theorem run_mode {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) (keep v : Bool) :
    let rows := family qs
    RunLe (prog keep) (time n rows.length rad) ⟨some (.identity .init), v, boundary rows n rad⟩
      ⟨some (.done (passes qs rad)), false, result keep rows n rad⟩ := by
  let rows := family qs
  let a := table (Equiv.refl (Fin n))
  let bad := PermutationPaddedDistanceScan.firstFailing 0 (Equiv.refl (Fin n)) qs (2 * rad)
  let w := (bad.map table).getD []
  let B := n * (2 * n + 1)
  obtain ⟨u, h₁⟩ := id_run keep rows n rad v
  have h₂ := copy_run keep false rows a n rad 0 u
  have h₃ := copy_run keep true rows a n rad rad false
  rw [Nat.add_zero] at h₂
  rw [show rad + rad = 2 * rad by omega] at h₃
  have h₄ := scan_run qs rad keep
  have ha : a.length ≤ B := PermutationSuccessorSeed.table_length_le _
  have hb : w.length ≤ B := by
    unfold w
    cases bad with
    | none => simp
    | some q => exact PermutationSuccessorSeed.table_length_le q
  have h₅ := cleanup_run keep (passes qs rad) rows a w n rad B ha hb
  have hS := scan_cost n rows.length a.length B (2 * rad) ha
  refine ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).mono ?_
  change PermutationIdentityTable.time n + (2 * rad + 2) + (2 * rad + 2) +
    PermutationPaddedDistanceScan.time n n a.length rows.length (2 * rad) + (B + 2 * rad + 1) ≤
    PermutationIdentityTable.time n + (4 * rad + 4) +
    PermutationPaddedDistanceScan.time n n B rows.length (2 * rad) + (B + 2 * rad + 1)
  omega

/- The plain prefilter preserves the full input layout and clears every private tape. -/
theorem run {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) (v : Bool) :
    let rows := family qs
    RunLe (prog false) (time n rows.length rad) ⟨some (.identity .init), v, boundary rows n rad⟩
      ⟨some (.done (passes qs rad)), false, boundary rows n rad⟩ := run_mode qs rad false v

/- Return with unary `2*rad` on `doubledRadius` for downstream size counters. -/
theorem run_keep {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) (v : Bool) :
    let rows := family qs
    RunLe (prog true) (time n rows.length rad) ⟨some (.identity .init), v, boundary rows n rad⟩
      ⟨some (.done (passes qs rad)), false, result true rows n rad⟩ := run_mode qs rad true v

/- The retained extra tape contains exactly the doubled unary radius. -/
theorem result_radius (rows : List Bool) (n rad : ℕ) :
    result true rows n rad doubledRadius = unary (2 * rad) := rfl

/- Embedding leaves unrelated caller stacks untouched in either retention mode. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} {keep : Bool} (hm : Embeds E φ (prog keep) M)
    {n : ℕ} (qs : List (Equiv.Perm (Fin n))) (rad : ℕ) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (boundary (family qs) n rad) S) :
    ∃ T, RunLe M (time n (family qs).length rad) ⟨some (φ (.identity .init)), v, S⟩
      ⟨some (φ (.done (passes qs rad))), false, T⟩ ∧
      Agree E (result keep (family qs) n rad) T ∧ Frame E S T :=
  runLe_embed φ hm (run_mode qs rad keep v) hS

end Cslib.Complexity.PermutationTwoRadiusFilter
