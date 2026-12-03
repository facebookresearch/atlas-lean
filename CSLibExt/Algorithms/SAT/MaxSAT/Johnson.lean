/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.MaxSAT.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Johnson's conditional-expectation algorithm for MAX-SAT

The algorithm assigns finite variables one by one, keeping an exact rational
score for the unassigned variables. A clause is a finset of literals and the
formula is a list: repeated literals have no effect, and repeated clauses
count separately. A clause with both signs of a variable is always true.

See Williamson and Shmoys, *The Design of Approximation Algorithms*, §5.2:
<https://www.designofapproxalgs.com/book.pdf>.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Algorithms.SAT.MaxSAT.Johnson

variable {n : ℕ}

/-- A clause over `n` variables, with each signed literal present at most once. -/
abbrev Clause (n : ℕ) := Finset (Lit n)

/-- A formula is a list of clauses; it counts duplicate clauses with multiplicity. -/
abbrev Formula (n : ℕ) := List (Clause n)

/-- A partial assignment has one optional Boolean for each variable. -/
abbrev Partial (n : ℕ) := Fin n → Option Bool

/-- For variable `i` set to `b`, this is one exactly when no literal on that
variable is made true in `C`. -/
def miss (C : Clause n) (i : Fin n) (b : Bool) : ℚ := if (i, b) ∈ C then 0 else 1

/-- Multiply by this factor to account for the literals on one variable.
An unassigned variable takes each of its two values with probability `1/2`. -/
def factor (C : Clause n) (p : Partial n) (i : Fin n) : ℚ :=
  match p i with
  | some b => miss C i b
  | none => (miss C i false + miss C i true) / 2

/-- The probability that a clause is satisfied under independent fair
completions of the partial assignment. The product has one factor per variable. -/
def clausePotential (C : Clause n) (p : Partial n) : ℚ := 1 - ∏ i, factor C p i

/-- The sum of the clause potentials, counting each occurrence of a clause. -/
def potential (F : Formula n) (p : Partial n) : ℚ := (F.map (clausePotential · p)).sum

/-- Set one variable to the specified Boolean, leaving all others unchanged. -/
def setBit (p : Partial n) (i : Fin n) (b : Bool) : Partial n := Function.update p i (some b)

private theorem factor_setBit_of_ne (C : Clause n) (p : Partial n) (i j : Fin n) (b : Bool)
    (h : j ≠ i) : factor C (setBit p i b) j = factor C p j := by
  simp [factor, setBit, Function.update_of_ne h]

private theorem prod_factor_split (C : Clause n) (p : Partial n) (i : Fin n) :
    (∏ j, factor C p j) = factor C p i * ∏ j ∈ Finset.univ.erase i, factor C p j :=
  (Finset.mul_prod_erase Finset.univ (factor C p) (Finset.mem_univ i)).symm

private theorem prod_factor_setBit (C : Clause n) (p : Partial n) (i : Fin n) (b : Bool) :
    (∏ j, factor C (setBit p i b) j) = miss C i b * ∏ j ∈ Finset.univ.erase i, factor C p j := by
  rw [prod_factor_split C (setBit p i b) i]
  have h : (∏ j ∈ Finset.univ.erase i, factor C (setBit p i b) j) =
      ∏ j ∈ Finset.univ.erase i, factor C p j :=
    Finset.prod_congr rfl fun j hj => factor_setBit_of_ne C p i j b (Finset.mem_erase.mp hj).1
  rw [h]
  simp [factor, setBit]

/-- At an unassigned variable, averaging the two successor clause potentials
recovers the current clause potential. -/
theorem clausePotential_split (C : Clause n) (p : Partial n) (i : Fin n) (hi : p i = none) :
    clausePotential C p =
      (clausePotential C (setBit p i false) + clausePotential C (setBit p i true)) / 2 := by
  unfold clausePotential
  rw [prod_factor_split C p i, prod_factor_setBit, prod_factor_setBit]
  simp only [factor, hi]
  ring

/-- At an unassigned variable, averaging the two successor scores recovers the
current score of the whole formula. -/
theorem potential_split (F : Formula n) (p : Partial n) (i : Fin n) (hi : p i = none) :
    potential F p = (potential F (setBit p i false) + potential F (setBit p i true)) / 2 := by
  induction F with
  | nil => simp [potential]
  | cons C F ih =>
    change clausePotential C p + potential F p =
      (clausePotential C (setBit p i false) + potential F (setBit p i false) +
        (clausePotential C (setBit p i true) + potential F (setBit p i true))) / 2
    rw [clausePotential_split C p i hi, ih]
    ring

/-- A step leaves a fixed variable alone. At a free variable it computes both
scores, chooses a better one (true on a tie), and reports two score evaluations. -/
def step (F : Formula n) (p : Partial n) (i : Fin n) : Partial n × ℕ :=
  if p i = none then
    let no := setBit p i false
    let yes := setBit p i true
    (if potential F no ≤ potential F yes then yes else no, 2)
  else (p, 0)

/-- A step never decreases the formula's score. -/
theorem potential_le_step (F : Formula n) (p : Partial n) (i : Fin n) :
    potential F p ≤ potential F (step F p i).1 := by
  by_cases hi : p i = none
  · rw [potential_split F p i hi]
    unfold step
    rw [ite_eq_left hi]
    dsimp only
    split <;> linarith
  · simp [step, hi]

private theorem step_assigned (F : Formula n) (p : Partial n) (i : Fin n) :
    (step F p i).1 i ≠ none := by
  by_cases hi : p i = none
  · unfold step
    rw [ite_eq_left hi]
    dsimp only
    split <;> simp [setBit]
  · simp [step, hi]

private theorem step_preserves (F : Formula n) (p : Partial n) (i j : Fin n)
    (hj : p j ≠ none) : (step F p i).1 j ≠ none := by
  by_cases he : j = i
  · subst j
    exact step_assigned F p i
  · by_cases hi : p i = none
    · unfold step
      rw [ite_eq_left hi]
      dsimp only
      split <;> simpa [setBit, Function.update_of_ne he]
    · simpa [step, hi]

/-- Process the given variable order, returning the final partial assignment
and the number of formula-score evaluations it performed. -/
def sweep (F : Formula n) : List (Fin n) → Partial n → Partial n × ℕ
  | [], p => (p, 0)
  | i :: is, p =>
    let s := step F p i
    let t := sweep F is s.1
    (t.1, s.2 + t.2)

/-- A sweep never decreases the formula's score, including on partial input. -/
theorem potential_le_sweep (F : Formula n) (is : List (Fin n)) (p : Partial n) :
    potential F p ≤ potential F (sweep F is p).1 := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih => exact (potential_le_step F p i).trans (ih _)

private theorem sweep_preserves (F : Formula n) (is : List (Fin n)) (p : Partial n)
    (j : Fin n) (hj : p j ≠ none) : (sweep F is p).1 j ≠ none := by
  induction is generalizing p with
  | nil => exact hj
  | cons i is ih => exact ih _ (step_preserves F p i j hj)

private theorem sweep_assigns (F : Formula n) (is : List (Fin n)) (p : Partial n)
    {j : Fin n} (hj : j ∈ is) : (sweep F is p).1 j ≠ none := by
  induction is generalizing p with
  | nil => simp at hj
  | cons i is ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact sweep_preserves F is (step F p j).1 j (step_assigned F p j)
    · exact ih _ hj

/-- At most two full formula scores are computed per position in the input order. -/
theorem sweep_evaluations_le (F : Formula n) (is : List (Fin n)) (p : Partial n) :
    (sweep F is p).2 ≤ 2 * is.length := by
  induction is generalizing p with
  | nil => simp [sweep]
  | cons i is ih =>
    have hs : (step F p i).2 ≤ 2 := by
      unfold step
      split <;> simp
    simp only [sweep, List.length_cons]
    have ht := ih (step F p i).1
    omega

/-- Start with no fixed variables and choose the bits in index order. The
completion defaults to false only for an unset variable, which cannot occur. -/
def assign (F : Formula n) : Fin n → Bool :=
  let p := (sweep F (List.finRange n) (fun _ => none)).1
  fun i => (p i).getD false

private theorem sweep_finRange_eq_some (F : Formula n) (i : Fin n) :
    (sweep F (List.finRange n) (fun _ => none)).1 i = some (assign F i) := by
  have h := sweep_assigns F (List.finRange n) (fun _ => none) (List.mem_finRange i)
  unfold assign
  cases hd : (sweep F (List.finRange n) (fun _ => none)).1 i with
  | none => exact (h hd).elim
  | some b => rfl

/-- The index-order sweep uses at most `2 * n` formula-score evaluations.
This is an evaluation count, not a Turing-machine time bound. -/
theorem assign_evaluations_le (F : Formula n) :
    (sweep F (List.finRange n) (fun _ => none)).2 ≤ 2 * n := by
  simpa using sweep_evaluations_le F (List.finRange n) (fun _ => none)

/-- Executable clause satisfaction, testing whether any variable makes a literal true. -/
def satisfied (C : Clause n) (x : Fin n → Bool) : Bool :=
  (List.finRange n).any fun i => decide ((i, x i) ∈ C)

/-- Executable clause satisfaction agrees with the stock MAX-SAT predicate. -/
theorem satisfied_iff (C : Clause n) (x : Fin n → Bool) :
    satisfied C x = true ↔ clauseSat x C := by
  simp only [satisfied, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(i, x i), hi, rfl⟩
  · rintro ⟨⟨i, b⟩, hb, he⟩
    exact ⟨i, he.symm ▸ hb⟩

/-- The number of satisfied clauses, including every occurrence of a repeated clause. -/
def satCount (F : Formula n) (x : Fin n → Bool) : ℕ := F.countP (satisfied · x)

private theorem clausePotential_full (C : Clause n) (x : Fin n → Bool) :
    clausePotential C (fun i => some (x i)) = if satisfied C x then 1 else 0 := by
  unfold clausePotential
  by_cases h : satisfied C x = true
  · obtain ⟨⟨i, b⟩, hb, he⟩ := (satisfied_iff C x).mp h
    change x i = b at he
    rw [prod_factor_split C (fun i => some (x i)) i]
    simp [h, factor, miss, he, hb]
  · have hnot : ¬ clauseSat x C := fun hc => h ((satisfied_iff C x).mpr hc)
    have hfactor (i : Fin n) : factor C (fun i => some (x i)) i = 1 := by
      have hm : (i, x i) ∉ C := fun hi => hnot ⟨_, hi, rfl⟩
      simp [factor, miss, hm]
    simp [h, hfactor]

/-- Once all variables are fixed, the potential is exactly the number of satisfied clauses. -/
theorem potential_full (F : Formula n) (x : Fin n → Bool) :
    potential F (fun i => some (x i)) = (satCount F x : ℚ) := by
  induction F with
  | nil => simp [potential, satCount]
  | cons C F ih =>
    change clausePotential C (fun i => some (x i)) + potential F (fun i => some (x i)) = _
    rw [clausePotential_full, ih]
    cases h : satisfied C x <;> simp [satCount, h, add_comm]

private theorem mem_sign_of_mem_image {C : Clause n} {i : Fin n} (hi : i ∈ C.image Prod.fst) :
    (i, false) ∈ C ∨ (i, true) ∈ C := by
  obtain ⟨⟨j, b⟩, hb, he⟩ := Finset.mem_image.mp hi
  change j = i at he
  subst j
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

private theorem half_pow_le {k m : ℕ} (h : k ≤ m) : (1 / 2 : ℚ) ^ m ≤ (1 / 2 : ℚ) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [pow_add]
  apply mul_le_of_le_one_right (by positivity)
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans (by norm_num)

/-- A clause containing both signs of some variable has potential one under every
partial assignment. -/
theorem clausePotential_eq_one_of_complementary (C : Clause n) (p : Partial n) (i : Fin n)
    (hf : (i, false) ∈ C) (ht : (i, true) ∈ C) : clausePotential C p = 1 := by
  unfold clausePotential
  rw [prod_factor_split C p i]
  have hzero : factor C p i = 0 := by
    cases hi : p i with
    | none => norm_num [factor, miss, hi, hf, ht]
    | some b => cases b <;> simp [factor, miss, hi, hf, ht]
  simp [hzero]

/-- With all variables free, a clause containing at least `k` distinct
literals is satisfied with probability at least `1 - (1/2)^k`. -/
theorem clausePotential_empty_ge (C : Clause n) (k : ℕ) (hk : k ≤ C.card) :
    1 - (1 / 2 : ℚ) ^ k ≤ clausePotential C (fun _ => none) := by
  by_cases hpair : ∃ i : Fin n, (i, false) ∈ C ∧ (i, true) ∈ C
  · obtain ⟨i, hf, ht⟩ := hpair
    rw [clausePotential_eq_one_of_complementary C (fun _ => none) i hf ht]
    exact sub_le_self _ (by positivity)
  · have hcard : (C.image Prod.fst).card = C.card := by
      apply Finset.card_image_of_injOn
      rintro ⟨i, a⟩ ha ⟨j, b⟩ hb (he : i = j)
      subst j
      cases a <;> cases b
      · rfl
      · exact (hpair ⟨i, ha, hb⟩).elim
      · exact (hpair ⟨i, hb, ha⟩).elim
      · rfl
    have hin (i : Fin n) (hi : i ∈ C.image Prod.fst) :
        factor C (fun _ => none) i = (1 / 2 : ℚ) := by
      rcases mem_sign_of_mem_image hi with hf | ht
      · have hnt : (i, true) ∉ C := fun ht => hpair ⟨i, hf, ht⟩
        norm_num [factor, miss, hf, hnt]
      · have hnf : (i, false) ∉ C := fun hf => hpair ⟨i, hf, ht⟩
        norm_num [factor, miss, hnf, ht]
    have hout (i : Fin n) (hi : i ∉ C.image Prod.fst) :
        factor C (fun _ => none) i = 1 := by
      have hf (b : Bool) : (i, b) ∉ C := fun h => hi (Finset.mem_image.mpr ⟨(i, b), h, rfl⟩)
      norm_num [factor, miss, hf]
    have hp : (∏ i, factor C (fun _ => none) i) = (1 / 2 : ℚ) ^ C.card := calc
      _ = ∏ i ∈ C.image Prod.fst, factor C (fun _ => none) i :=
        (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => hout i hi).symm
      _ = ∏ _i ∈ C.image Prod.fst, (1 / 2 : ℚ) := Finset.prod_congr rfl hin
      _ = _ := by rw [Finset.prod_const, hcard]
    rw [clausePotential, hp]
    exact sub_le_sub_left (half_pow_le hk) 1

/-- If every clause has at least `k` distinct literals, the initial potential
is at least `1 - (1/2)^k` times the number of clause occurrences. -/
theorem potential_empty_ge (F : Formula n) (k : ℕ) (h : ∀ C ∈ F, k ≤ C.card) :
    (1 - (1 / 2 : ℚ) ^ k) * F.length ≤ potential F (fun _ => none) := by
  induction F with
  | nil => simp [potential]
  | cons C F ih =>
    have hc := clausePotential_empty_ge C k (h C (List.mem_cons_self ..))
    have hf := ih (fun D hd => h D (List.mem_cons_of_mem C hd))
    simp only [potential, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.map_cons, List.sum_cons]
    change _ ≤ clausePotential C (fun _ => none) + potential F (fun _ => none)
    linarith only [hc, hf]

/-- Johnson's assignment satisfies at least a `1 - (1/2)^k` fraction of all
clauses when each clause has at least `k` distinct literals. -/
theorem assign_guarantee (F : Formula n) (k : ℕ) (h : ∀ C ∈ F, k ≤ C.card) :
    (1 - (1 / 2 : ℚ) ^ k) * F.length ≤ (satCount F (assign F) : ℚ) := by
  have hs := (potential_empty_ge F k h).trans (potential_le_sweep F (List.finRange n) fun _ => none)
  rw [funext (sweep_finRange_eq_some F), potential_full] at hs
  exact hs

/-- If each clause has at least `k` distinct literals, Johnson's assignment satisfies at
least `1 - (1/2)^k` times as many clauses as any assignment, in particular an optimal one. -/
theorem assign_approximation (F : Formula n) (k : ℕ) (h : ∀ C ∈ F, k ≤ C.card)
    (x : Fin n → Bool) : (1 - (1 / 2 : ℚ) ^ k) * satCount F x ≤ satCount F (assign F) := by
  have hcount : satCount F x ≤ F.length := List.countP_le_length
  have hk : (0 : ℚ) ≤ 1 - (1 / 2 : ℚ) ^ k := by
    simpa using sub_nonneg.mpr (half_pow_le (Nat.zero_le k))
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) hk).trans (assign_guarantee F k h)

private theorem factor_dyadic (C : Clause n) (p : Partial n) (i : Fin n) :
    ∃ z : ℕ, z ≤ 2 ∧ factor C p i = (z : ℚ) / 2 := by
  cases hi : p i with
  | none =>
    by_cases hf : (i, false) ∈ C <;> by_cases ht : (i, true) ∈ C
    · exact ⟨0, by decide, by norm_num [factor, miss, hi, hf, ht]⟩
    · exact ⟨1, by decide, by norm_num [factor, miss, hi, hf, ht]⟩
    · exact ⟨1, by decide, by norm_num [factor, miss, hi, hf, ht]⟩
    · exact ⟨2, by decide, by norm_num [factor, miss, hi, hf, ht]⟩
  | some b =>
    by_cases hb : (i, b) ∈ C
    · exact ⟨0, by decide, by norm_num [factor, miss, hi, hb]⟩
    · exact ⟨2, by decide, by norm_num [factor, miss, hi, hb]⟩

private theorem prod_factor_dyadic (C : Clause n) (p : Partial n) (s : Finset (Fin n)) :
    ∃ z : ℕ, z ≤ 2 ^ s.card ∧ (∏ i ∈ s, factor C p i) = (z : ℚ) / 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, h⟩ := factor_dyadic C p i
    obtain ⟨w, hw, g⟩ := ih
    refine ⟨w * z, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ]
      exact Nat.mul_le_mul hw hz
    · rw [Finset.prod_insert hi, h, g, Finset.card_insert_of_notMem hi, Nat.cast_mul, pow_succ,
        div_mul_div_comm]
      ac_rfl

private theorem clausePotential_dyadic (C : Clause n) (p : Partial n) :
    ∃ z : ℕ, z ≤ 2 ^ n ∧ clausePotential C p = (z : ℚ) / 2 ^ n := by
  obtain ⟨z, hz, h⟩ := prod_factor_dyadic C p Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hz h
  refine ⟨2 ^ n - z, Nat.sub_le .., ?_⟩
  rw [clausePotential, h, Nat.cast_sub hz, Nat.cast_pow, Nat.cast_ofNat, sub_div,
    div_self (by positivity : (2 : ℚ) ^ n ≠ 0)]

/-- Each formula score has a common denominator `2^n` and a natural numerator
at most `2^n` times the number of clause occurrences. -/
theorem potential_dyadic (F : Formula n) (p : Partial n) :
    ∃ z : ℕ, z ≤ 2 ^ n * F.length ∧ potential F p = (z : ℚ) / 2 ^ n := by
  induction F with
  | nil => exact ⟨0, by simp, by simp [potential]⟩
  | cons C F ih =>
    obtain ⟨a, ha, h⟩ := clausePotential_dyadic C p
    obtain ⟨b, hb, g⟩ := ih
    refine ⟨a + b, ?_, ?_⟩
    · rw [List.length_cons, Nat.mul_add, Nat.mul_one,
        Nat.add_comm (2 ^ n * F.length) (2 ^ n)]
      exact Nat.add_le_add ha hb
    · change clausePotential C p + potential F p = _
      rw [h, g, Nat.cast_add, add_div]

end Cslib.Algorithms.SAT.MaxSAT.Johnson
