/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Semipositive finite ground normal programs with a fixed EDB

A finite ground normal program `P` over atoms `α` is *semipositive on* a finite set `edb` of
extensional atoms when no rule head lies in `edb` and every negated body atom lies in `edb`.
Given an input instance `E ⊆ edb` of EDB facts, the *semipositive step*
`E ∪ C_P(J, E)` keeps `E` and adds the split consequences of `J` with the negative input frozen
at `E` (`NormalProgram.finSplitConsequence`). Iterating the step from `E` yields an increasing
chain of finite sets bounded by `P.atoms ∪ E`, so it stabilizes after at most
`(P.atoms ∪ E).card` steps. Its limit is a model of `P` whose restriction to `edb` equals `E`,
and it is the least such model.

This is the one-stratum case of stratified evaluation: lower-stratum negative inputs are frozen
while the positive closure is computed. Definite programs are the special case where the frozen
input is irrelevant and the step agrees with `T_P`.

## Main definitions

- `NormalProgram.IsSemipositiveOn`: heads avoid `edb`, negated body atoms lie in `edb`.
- `NormalProgram.semipositiveStep`: `J ↦ E ∪ C_P(J, E)` with the EDB input `E` fixed.
- `NormalProgram.semipositiveIterate`: iteration of the step from `E`.
- `NormalProgram.semipositiveClosure`: the iterate at `(P.atoms ∪ E).card + 1`, a fixpoint.

## Main results

- `NormalProgram.monotone_semipositiveStep`: the step is monotone in `J`.
- `NormalProgram.semipositiveStep_inter_edb_eq`,
  `NormalProgram.semipositiveIterate_inter_edb_eq`: the EDB restriction stays exactly `E`.
- `NormalProgram.exists_fixpoint_le_card`, `NormalProgram.isFixpoint_semipositiveClosure`:
  finite stabilization at or below the cardinality bound.
- `NormalProgram.isFinModel_semipositiveClosure`: the closure is a model of `P`.
- `NormalProgram.isLeast_semipositiveClosure`: the closure is the least model with EDB
  restriction exactly `E`.
- `NormalProgram.semipositiveStep_eq_union_finImmediateConsequence_of_isDefinite`: the
  all-positive special case agrees with `T_P`.
- `NormalProgram.not_isSemipositiveOn_of_head_mem_neg`,
  `NormalProgram.not_isSemipositiveOn_of_neg_mem_heads`: negating a derived atom fails the
  precondition.

## References

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Theorem 15.2.2 and Remark 15.2.3 (pp. 377-378): a semipositive datalog program with negation
  has a unique minimal model with EDB restriction equal to the input, which is the limit of the
  iterates of `T_P` from the input.
- The AFP entry `Stratified_Datalog` (BSD license): `strat_wf` requires negative dependencies to
  strictly increase rank, and `solve_pg_least_solution` builds the least solution of a finite
  well-stratified program under the stratum-sensitive order.
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

namespace NormalProgram

variable [DecidableEq α]

/-- **Semipositive program on extensional atoms.** A finite ground normal program `P` is
semipositive on the finite set `edb` of extensional atoms when no rule head lies in `edb` and
every negated body atom of every rule lies in `edb`. Positive body atoms may be extensional or
intensional. -/
def IsSemipositiveOn (P : NormalProgram α) (edb : Finset α) : Prop :=
  (∀ r ∈ P, r.head ∉ edb) ∧ ∀ r ∈ P, ∀ a ∈ r.neg, a ∈ edb

instance (P : NormalProgram α) (edb : Finset α) : Decidable (P.IsSemipositiveOn edb) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ _))

/-- **Semipositive step with a fixed EDB input.** Given the EDB facts `E`, the step maps `J` to
`E ∪ C_P(J, E)`: it keeps the input and adds the heads of the rules whose positive body is
contained in `J` and whose negated body avoids `E`. -/
def semipositiveStep (P : NormalProgram α) (E J : Finset α) : Finset α :=
  E ∪ P.finSplitConsequence J E

/-- **Semipositive iteration from the EDB input.** The `0`-th iterate is `E` and each further
iterate applies `NormalProgram.semipositiveStep` with `E` fixed. -/
def semipositiveIterate (P : NormalProgram α) (E : Finset α) : ℕ → Finset α
  | 0 => E
  | n + 1 => P.semipositiveStep E (semipositiveIterate P E n)

/-- **Semipositive closure of the EDB input.** The iterate at `(P.atoms ∪ E).card + 1`, which is a
fixpoint of the step and hence stable under further iteration. -/
def semipositiveClosure (P : NormalProgram α) (E : Finset α) : Finset α :=
  P.semipositiveIterate E ((P.atoms ∪ E).card + 1)

/-- Membership in the semipositive step unfolds to membership in `E` or in the split
consequences. -/
@[simp]
theorem mem_semipositiveStep {P : NormalProgram α} {E J : Finset α} {a : α} :
    a ∈ P.semipositiveStep E J ↔ a ∈ E ∨ a ∈ P.finSplitConsequence J E := by
  simp [semipositiveStep]

/-- The EDB input is contained in every semipositive step. -/
theorem subset_left_semipositiveStep (P : NormalProgram α) (E J : Finset α) :
    E ⊆ P.semipositiveStep E J :=
  Finset.subset_union_left

/-- The split consequences are contained in the semipositive step. -/
theorem finSplitConsequence_subset_semipositiveStep (P : NormalProgram α) (E J : Finset α) :
    P.finSplitConsequence J E ⊆ P.semipositiveStep E J :=
  Finset.subset_union_right

/-- `C_P(J, K)` consists of heads of rules of `P`. -/
theorem finSplitConsequence_subset_heads (P : NormalProgram α) (J K : Finset α) :
    P.finSplitConsequence J K ⊆ P.heads := by
  intro a ha
  rw [mem_finSplitConsequence] at ha
  obtain ⟨r, hr, _, rfl⟩ := ha
  exact Finset.mem_image.mpr ⟨r, hr, rfl⟩

/-- **The semipositive step is monotone in `J`.** This reuses
`NormalProgram.finSplitConsequence_mono_left` with the negative input frozen at `E`. -/
theorem monotone_semipositiveStep (P : NormalProgram α) (E : Finset α) :
    Monotone (P.semipositiveStep E) := by
  intro J J' h
  unfold semipositiveStep
  exact Finset.union_subset_union Finset.Subset.rfl
    (finSplitConsequence_mono_left P E h)

/-- Every semipositive step lies inside `P.atoms ∪ E`: consequences are heads, hence atoms. -/
theorem semipositiveStep_subset_atoms_union (P : NormalProgram α) (E J : Finset α) :
    P.semipositiveStep E J ⊆ P.atoms ∪ E := by
  unfold semipositiveStep
  rw [Finset.union_subset_iff]
  refine ⟨Finset.subset_union_right, ?_⟩
  exact (finSplitConsequence_subset_heads P J E).trans
    ((heads_subset_atoms P).trans Finset.subset_union_left)

/-- The `0`-th semipositive iterate is the EDB input. -/
@[simp]
theorem semipositiveIterate_zero (P : NormalProgram α) (E : Finset α) :
    P.semipositiveIterate E 0 = E :=
  rfl

/-- The `(n+1)`-st semipositive iterate applies the step to the `n`-th iterate. -/
@[simp]
theorem semipositiveIterate_succ (P : NormalProgram α) (E : Finset α) (n : ℕ) :
    P.semipositiveIterate E (n + 1) = P.semipositiveStep E (P.semipositiveIterate E n) :=
  rfl

/-- The EDB input is contained in every semipositive iterate. -/
theorem subset_semipositiveIterate (P : NormalProgram α) (E : Finset α) (n : ℕ) :
    E ⊆ P.semipositiveIterate E n := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n _ =>
    rw [semipositiveIterate_succ]
    exact subset_left_semipositiveStep P E _

/-- Semipositive iterates increase at each step. -/
theorem semipositiveIterate_subset_succ (P : NormalProgram α) (E : Finset α) (n : ℕ) :
    P.semipositiveIterate E n ⊆ P.semipositiveIterate E (n + 1) := by
  induction n with
  | zero =>
    rw [semipositiveIterate_zero, semipositiveIterate_succ]
    exact subset_left_semipositiveStep P E _
  | succ n ih =>
    rw [semipositiveIterate_succ, semipositiveIterate_succ]
    exact monotone_semipositiveStep P E ih

/-- Semipositive iterates are monotone in the step count. -/
theorem semipositiveIterate_mono (P : NormalProgram α) (E : Finset α) {n m : ℕ}
    (h : n ≤ m) : P.semipositiveIterate E n ⊆ P.semipositiveIterate E m := by
  have hstep : ∀ i, P.semipositiveIterate E i ⊆ P.semipositiveIterate E (i + 1) :=
    semipositiveIterate_subset_succ P E
  have hadd : ∀ k, P.semipositiveIterate E n ⊆ P.semipositiveIterate E (n + k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact Finset.Subset.rfl
    | succ k ih =>
      have heq : n + (k + 1) = (n + k) + 1 := by omega
      rw [heq]
      exact ih.trans (hstep _)
  have hm : m = n + (m - n) := (Nat.add_sub_cancel' h).symm
  rw [hm]
  exact hadd _

/-- Every semipositive iterate lies inside `P.atoms ∪ E`. -/
theorem semipositiveIterate_subset_atoms_union (P : NormalProgram α) (E : Finset α) (n : ℕ) :
    P.semipositiveIterate E n ⊆ P.atoms ∪ E := by
  induction n with
  | zero =>
    rw [semipositiveIterate_zero]
    exact Finset.subset_union_right
  | succ n _ =>
    rw [semipositiveIterate_succ]
    exact semipositiveStep_subset_atoms_union P E _

/-- **The semipositive step preserves the EDB restriction.** If no rule head lies in `edb` and
`E ⊆ edb`, then the restriction of `P.semipositiveStep E J` to `edb` equals `E` exactly, for
every `J`. -/
theorem semipositiveStep_inter_edb_eq (P : NormalProgram α) {edb E J : Finset α}
    (hhead : ∀ r ∈ P, r.head ∉ edb) (hE : E ⊆ edb) :
    (P.semipositiveStep E J) ∩ edb = E := by
  ext a
  simp only [Finset.mem_inter, mem_semipositiveStep]
  constructor
  · rintro ⟨haE | haC, haedb⟩
    · exact haE
    · exfalso
      have haheads := finSplitConsequence_subset_heads P J E haC
      unfold heads at haheads
      rw [Finset.mem_image] at haheads
      obtain ⟨r, hr, rfl⟩ := haheads
      exact hhead r hr haedb
  · intro haE
    exact ⟨Or.inl haE, hE haE⟩

/-- **Semipositive iterates preserve the EDB restriction.** Under the same hypotheses, every
iterate restricts to exactly `E` on `edb`. -/
theorem semipositiveIterate_inter_edb_eq (P : NormalProgram α) {edb E : Finset α}
    (hhead : ∀ r ∈ P, r.head ∉ edb) (hE : E ⊆ edb) (n : ℕ) :
    (P.semipositiveIterate E n) ∩ edb = E := by
  induction n with
  | zero =>
    rw [semipositiveIterate_zero]
    ext a
    simp only [Finset.mem_inter]
    constructor
    · intro h
      exact h.1
    · intro haE
      exact ⟨haE, hE haE⟩
  | succ n _ =>
    rw [semipositiveIterate_succ]
    exact semipositiveStep_inter_edb_eq P hhead hE

/-- The EDB input is contained in the semipositive closure. -/
theorem subset_semipositiveClosure (P : NormalProgram α) (E : Finset α) :
    E ⊆ P.semipositiveClosure E := by
  unfold semipositiveClosure
  exact subset_semipositiveIterate P E _

/-- The semipositive closure lies inside `P.atoms ∪ E`. -/
theorem semipositiveClosure_subset_atoms_union (P : NormalProgram α) (E : Finset α) :
    P.semipositiveClosure E ⊆ P.atoms ∪ E := by
  unfold semipositiveClosure
  exact semipositiveIterate_subset_atoms_union P E _

/-- The semipositive closure restricts to exactly `E` on `edb`. -/
theorem semipositiveClosure_inter_edb_eq (P : NormalProgram α) {edb E : Finset α}
    (hhead : ∀ r ∈ P, r.head ∉ edb) (hE : E ⊆ edb) :
    (P.semipositiveClosure E) ∩ edb = E := by
  unfold semipositiveClosure
  exact semipositiveIterate_inter_edb_eq P hhead hE _

/-- **Finite stabilization at or below the cardinality bound.** Some iterate at step `n ≤
(P.atoms ∪ E).card` is already a fixpoint of the step. Otherwise every step strictly grows the
iterate and the `(card + 1)`-st iterate would be too large for `P.atoms ∪ E`. -/
theorem exists_fixpoint_le_card (P : NormalProgram α) (E : Finset α) :
    ∃ n ≤ (P.atoms ∪ E).card,
      P.semipositiveStep E (P.semipositiveIterate E n) = P.semipositiveIterate E n := by
  set B := (P.atoms ∪ E).card with hB
  by_contra hcon
  push Not at hcon
  have hlt : ∀ n ≤ B,
      (P.semipositiveIterate E n).card < (P.semipositiveIterate E (n + 1)).card := by
    intro n hn
    have hne : P.semipositiveStep E (P.semipositiveIterate E n) ≠
        P.semipositiveIterate E n :=
      hcon n hn
    have hsub : P.semipositiveIterate E n ⊆ P.semipositiveIterate E (n + 1) :=
      semipositiveIterate_subset_succ P E n
    have hne' : P.semipositiveIterate E n ≠ P.semipositiveIterate E (n + 1) := by
      have hstep : P.semipositiveIterate E (n + 1) =
          P.semipositiveStep E (P.semipositiveIterate E n) :=
        semipositiveIterate_succ P E n
      rw [hstep]
      exact Ne.symm hne
    have hss : P.semipositiveIterate E n ⊂ P.semipositiveIterate E (n + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩
    exact Finset.card_lt_card hss
  have hbound : ∀ n, n ≤ B + 1 →
      (P.semipositiveIterate E 0).card + n ≤ (P.semipositiveIterate E n).card := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hks
      have hk_le : k ≤ B + 1 := by omega
      have ih' := ih hk_le
      have hk_lt : k ≤ B := by omega
      have hlt_k := hlt k hk_lt
      omega
  have hbig := hbound (B + 1) le_rfl
  have hle : (P.semipositiveIterate E (B + 1)).card ≤ B := by
    have hsub := semipositiveIterate_subset_atoms_union P E (B + 1)
    rw [hB] at *
    exact Finset.card_le_card hsub
  omega

/-- Iterates past a fixpoint stay constant. -/
theorem semipositiveIterate_eq_of_fixpoint (P : NormalProgram α) (E : Finset α) {n : ℕ}
    (hfix : P.semipositiveStep E (P.semipositiveIterate E n) = P.semipositiveIterate E n)
    {m : ℕ} (hm : n ≤ m) : P.semipositiveIterate E m = P.semipositiveIterate E n := by
  have hadd : ∀ k, P.semipositiveIterate E (n + k) = P.semipositiveIterate E n := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have heq : n + (k + 1) = (n + k) + 1 := by omega
      rw [heq, semipositiveIterate_succ, ih, hfix]
  have hm' : m = n + (m - n) := (Nat.add_sub_cancel' hm).symm
  rw [hm']
  exact hadd _

/-- **The semipositive closure is a fixpoint of the step.** -/
theorem isFixpoint_semipositiveClosure (P : NormalProgram α) (E : Finset α) :
    P.semipositiveStep E (P.semipositiveClosure E) = P.semipositiveClosure E := by
  unfold semipositiveClosure
  obtain ⟨n, hn_le, hn_fix⟩ := exists_fixpoint_le_card P E
  have hn_le_succ : n ≤ (P.atoms ∪ E).card + 1 := Nat.le_succ_of_le hn_le
  have heq : P.semipositiveIterate E ((P.atoms ∪ E).card + 1) =
      P.semipositiveIterate E n :=
    semipositiveIterate_eq_of_fixpoint P E hn_fix hn_le_succ
  rw [heq]
  exact hn_fix

/-- A fixpoint of the semipositive step containing `E` is a model of `P`: every rule firing in
`T_P(J)` also fires in `C_P(J, E)` since `E ⊆ J`. No semipositivity hypothesis is needed. -/
theorem isFinModel_of_semipositiveStep_fixpoint (P : NormalProgram α) {E J : Finset α}
    (hEJ : E ⊆ J) (hfix : P.semipositiveStep E J = J) : P.IsFinModel J := by
  rw [isFinModel_iff_finImmediateConsequence_subset]
  intro a ha
  rw [mem_finImmediateConsequence] at ha
  obtain ⟨r, hr, hb, rfl⟩ := ha
  have hC : r.head ∈ P.finSplitConsequence J E := by
    rw [mem_finSplitConsequence]
    refine ⟨r, hr, ⟨hb.1, ?_⟩, rfl⟩
    intro b hbneg hbE
    exact hb.2 b hbneg (hEJ hbE)
  have hstep : r.head ∈ P.semipositiveStep E J :=
    finSplitConsequence_subset_semipositiveStep P E J hC
  rw [hfix] at hstep
  exact hstep

/-- **The semipositive closure is a model of `P`.** -/
theorem isFinModel_semipositiveClosure (P : NormalProgram α) (E : Finset α) :
    P.IsFinModel (P.semipositiveClosure E) :=
  isFinModel_of_semipositiveStep_fixpoint P (subset_semipositiveClosure P E)
    (isFixpoint_semipositiveClosure P E)

/-- Every semipositive iterate is contained in every model with EDB restriction exactly `E`.
The negative case uses semipositivity: a negated atom lies in `edb`, so membership in `M`
would force membership in `M ∩ edb = E`. -/
theorem semipositiveIterate_subset_of_isFinModel (P : NormalProgram α) {edb E M : Finset α}
    (hP : P.IsSemipositiveOn edb)
    (hM : P.IsFinModel M) (hMedb : M ∩ edb = E) (n : ℕ) :
    P.semipositiveIterate E n ⊆ M := by
  have hEM : E ⊆ M := by
    intro a haE
    have haedb : a ∈ M ∩ edb := by
      rw [hMedb]
      exact haE
    exact (Finset.mem_inter.mp haedb).1
  induction n with
  | zero =>
    rw [semipositiveIterate_zero]
    exact hEM
  | succ n ih =>
    rw [semipositiveIterate_succ]
    unfold semipositiveStep
    rw [Finset.union_subset_iff]
    refine ⟨hEM, ?_⟩
    intro a haC
    rw [mem_finSplitConsequence] at haC
    obtain ⟨r, hr, ⟨hpos, hnegE⟩, rfl⟩ := haC
    apply hM r hr
    refine ⟨?_, ?_⟩
    · intro b hbpos
      exact ih (hpos b hbpos)
    · intro b hbneg hbM
      have hbedb : b ∈ edb := hP.2 r hr b hbneg
      have hbInter : b ∈ M ∩ edb := Finset.mem_inter.mpr ⟨hbM, hbedb⟩
      rw [hMedb] at hbInter
      exact hnegE b hbneg hbInter

/-- **The semipositive closure is the least model with EDB restriction exactly `E`.**
(Abiteboul, Hull and Vianu, Theorem 15.2.2, one-stratum finite case.) -/
theorem isLeast_semipositiveClosure (P : NormalProgram α) {edb E : Finset α}
    (hP : P.IsSemipositiveOn edb) (hE : E ⊆ edb) :
    IsLeast {M | P.IsFinModel M ∧ M ∩ edb = E} (P.semipositiveClosure E) := by
  constructor
  · constructor
    · exact isFinModel_semipositiveClosure P E
    · exact semipositiveClosure_inter_edb_eq P hP.1 hE
  · intro M hM
    simp only [Set.mem_ofPred_eq] at hM
    obtain ⟨hMmodel, hMedb⟩ := hM
    show P.semipositiveClosure E ⊆ M
    unfold semipositiveClosure
    exact semipositiveIterate_subset_of_isFinModel P hP hMmodel hMedb _

omit [DecidableEq α] in
/-- A definite program with no head in `edb` is semipositive on `edb`, since its negated bodies
are empty. -/
theorem isSemipositiveOn_of_isDefinite_of_heads_disjoint (P : NormalProgram α)
    {edb : Finset α} (hP : P.IsDefinite) (hhead : ∀ r ∈ P, r.head ∉ edb) :
    P.IsSemipositiveOn edb := by
  refine ⟨hhead, ?_⟩
  intro r hr a ha
  have hneg : r.neg = ∅ := hP r hr
  rw [hneg] at ha
  exact absurd ha (Finset.notMem_empty a)

/-- For a definite program, the split consequences agree with `T_P`: the frozen input is
irrelevant. -/
theorem finSplitConsequence_eq_finImmediateConsequence_of_isDefinite
    {P : NormalProgram α} (hP : P.IsDefinite) (J E : Finset α) :
    P.finSplitConsequence J E = P.finImmediateConsequence J := by
  rw [finSplitConsequence_eq_of_isDefinite hP J E J]
  rw [← finImmediateConsequence_eq_finSplitConsequence]

/-- **All-positive special case.** For a definite program, the semipositive step is `E ∪ T_P(J)`,
so with `E = ∅` it is exactly `T_P(J)`. -/
theorem semipositiveStep_eq_union_finImmediateConsequence_of_isDefinite
    {P : NormalProgram α} (hP : P.IsDefinite) (E J : Finset α) :
    P.semipositiveStep E J = E ∪ P.finImmediateConsequence J := by
  unfold semipositiveStep
  rw [finSplitConsequence_eq_finImmediateConsequence_of_isDefinite hP]

/-- For a definite program with empty EDB input, the semipositive step is `T_P`. -/
theorem semipositiveStep_eq_finImmediateConsequence_of_isDefinite_of_empty
    {P : NormalProgram α} (hP : P.IsDefinite) (J : Finset α) :
    P.semipositiveStep ∅ J = P.finImmediateConsequence J := by
  rw [semipositiveStep_eq_union_finImmediateConsequence_of_isDefinite hP]
  exact Finset.empty_union _

/-- For a definite program with empty EDB input, each semipositive iterate applies `T_P` to the
previous iterate. -/
theorem semipositiveIterate_succ_eq_finImmediateConsequence_of_isDefinite_of_empty
    {P : NormalProgram α} (hP : P.IsDefinite) (n : ℕ) :
    P.semipositiveIterate ∅ (n + 1) =
      P.finImmediateConsequence (P.semipositiveIterate ∅ n) := by
  rw [semipositiveIterate_succ]
  exact semipositiveStep_eq_finImmediateConsequence_of_isDefinite_of_empty hP _

omit [DecidableEq α] in
/-- A rule whose head occurs in its own negated body, such as `p ← not p`, rules out
semipositivity on every `edb`. -/
theorem not_isSemipositiveOn_of_head_mem_neg (P : NormalProgram α)
    {r : GroundRule α} (hr : r ∈ P) (hmem : r.head ∈ r.neg) (edb : Finset α) :
    ¬P.IsSemipositiveOn edb := by
  rintro ⟨hhead, hneg⟩
  exact hhead r hr (hneg r hr _ hmem)

/-- Negating a derived atom rules out semipositivity on every `edb`: a negated atom that heads
some rule would have to lie both inside and outside `edb`. -/
theorem not_isSemipositiveOn_of_neg_mem_heads (P : NormalProgram α)
    {r : GroundRule α} {a : α} (hr : r ∈ P) (hmem : a ∈ r.neg)
    (hheads : a ∈ P.heads) (edb : Finset α) : ¬P.IsSemipositiveOn edb := by
  rintro ⟨hhead, hneg⟩
  unfold heads at hheads
  rw [Finset.mem_image] at hheads
  obtain ⟨r', hr', heq⟩ := hheads
  have hnotin : a ∉ edb := by
    rw [← heq]
    exact hhead r' hr'
  exact hnotin (hneg r hr a hmem)

end NormalProgram

end Cslib.LogicProgramming
