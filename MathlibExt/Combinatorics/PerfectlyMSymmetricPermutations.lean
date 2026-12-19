/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Perfectly m-symmetric permutations

The definitions describe permutation patterns, their counts, perfect symmetry, and the
existence-and-infinitude conjecture. The theorem `conjecture_refuted` follows
from nonexistence at `m = 4`: the square of the signed inversion sum equals the four-position
sum plus four times the three-position sum plus twice the diagonal sum. Four-pattern balance
makes the signed sum and the four-position sum zero and the three-position sum nonnegative,
while the diagonal sum is positive once `n` is at least `2`. This is a contradiction.

G. Beniamini, N. Lavee, N. Linial, How balanced can permutations be?, Combinatorica (2024),
https://arxiv.org/abs/2306.16954.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
  `AMR-030-0034`), CC BY 4.0.

Clause inventory from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html):

- (C1) `m : ℕ` with `1 ≤ m`.
- (C2) `n : ℕ` with `m ≤ n`.
- (C3) `permN : Equiv.Perm (Fin n)` for permutations on `n` symbols.
- (C4) `permM : Equiv.Perm (Fin m)` for permutations on `m` symbols.
- (C5) Occurrence via `e : Fin m → Fin n` with `StrictMono e` and
  `∀ i j, (permM i < permM j ↔ permN (e i) < permN (e j))`.
- (C6) Count via `Nat.card` of such `e`.
- (C7) Exact value `Nat.factorial n / (Nat.factorial m ^ 2 * Nat.factorial (n - m))`.
- (C8) Perfectly `m`-symmetric: `1 ≤ m ∧ m ≤ n ∧ ∀ permM, count = exact value`.
- (C9) Open threshold `3 < m` (Yes for `m = 1, 2, 3` is context only).
- (C10) Existence: `∃ n, ∃ permN, perfectly m-symmetric`.
- (C11) Infinitude: `Set.Infinite` of pairs in `Sigma (fun n : ℕ => Equiv.Perm (Fin n))`
  satisfying perfectly `m`-symmetric.
- (C12) Combined question: `∀ m : ℕ, 3 < m → (existence ∧ infinitude)`.

The classical pattern reading is forced by the source formula `n!/(m!^2*(n-m)!)`, which equals
`C(n,m)/m!`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted

/-- Pattern occurrence from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): `e` is strictly monotone and preserves relative order between `permM` and `permN`. -/
def IsPatternOccurrence (m n : ℕ) (permN : Equiv.Perm (Fin n)) (permM : Equiv.Perm (Fin m))
    (e : Fin m → Fin n) : Prop :=
  StrictMono e ∧ ∀ i j : Fin m, (permM i < permM j ↔ permN (e i) < permN (e j))

/-- Pattern count from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): number of strictly monotone embeddings giving pattern `permM` inside `permN`. -/
noncomputable def patternCount (m n : ℕ) (permN : Equiv.Perm (Fin n))
    (permM : Equiv.Perm (Fin m)) : ℕ :=
  Nat.card { e : Fin m → Fin n // IsPatternOccurrence m n permN permM e }

/-- Perfectly m-symmetric permutation from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): `1 ≤ m`, `m ≤ n`, and every `permM` has count equal to `n!/(m!^2*(n-m)!)`. -/
noncomputable def IsPerfectlyMSymmetric (m n : ℕ) (permN : Equiv.Perm (Fin n)) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ ∀ permM : Equiv.Perm (Fin m),
    patternCount m n permN permM =
      Nat.factorial n / (Nat.factorial m ^ 2 * Nat.factorial (n - m))

/-- Open infinitude and existence question from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): for every `m` with `3 < m`, there exists a perfectly m-symmetric permutation and infinitely many such pairs exist. -/
noncomputable def conjecture : Prop :=
  ∀ m : ℕ, 3 < m →
    ((∃ n : ℕ, ∃ permN : Equiv.Perm (Fin n), IsPerfectlyMSymmetric m n permN) ∧
      Set.Infinite
        { p : Sigma (fun n : ℕ => Equiv.Perm (Fin n)) | IsPerfectlyMSymmetric m p.1 p.2 })

private noncomputable def inducedPattern {m n : ℕ} (permN : Equiv.Perm (Fin n))
    (e : Fin m → Fin n) : Equiv.Perm (Fin m) :=
  (Tuple.sort (permN ∘ e)).symm

private theorem inducedPattern_occurrence {m n : ℕ} (permN : Equiv.Perm (Fin n))
    (e : Fin m → Fin n) (he : StrictMono e) :
    IsPatternOccurrence m n permN (inducedPattern permN e) e := by
  have hs : StrictMono ((permN ∘ e) ∘ Tuple.sort (permN ∘ e)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((permN.injective.comp he.injective).comp (Tuple.sort _).injective)
  refine ⟨he, fun i j => ?_⟩
  simpa [inducedPattern, Function.comp_def] using
    (hs.lt_iff_lt (a := inducedPattern permN e i) (b := inducedPattern permN e j)).symm

private theorem pattern_unique {m n : ℕ} (permN : Equiv.Perm (Fin n))
    (permM : Equiv.Perm (Fin m)) (e : Fin m → Fin n)
    (h : IsPatternOccurrence m n permN permM e) :
    permM = inducedPattern permN e := by
  have hs : StrictMono ((permN ∘ e) ∘ permM.symm) := by
    intro i j hij
    apply (h.2 (permM.symm i) (permM.symm j)).mp
    simpa using hij
  have hu := Tuple.unique_monotone hs.monotone (Tuple.monotone_sort (permN ∘ e))
  have hp : permM.symm = Tuple.sort (permN ∘ e) := by
    apply Equiv.ext
    intro i
    exact (permN.injective.comp h.1.injective) (congrFun hu i)
  simpa [inducedPattern] using congrArg Equiv.symm hp

private noncomputable def occurrenceEquiv (m n : ℕ) (permN : Equiv.Perm (Fin n)) :
    (Σ permM : Equiv.Perm (Fin m),
      {e : Fin m → Fin n // IsPatternOccurrence m n permN permM e}) ≃
        {e : Fin m → Fin n // StrictMono e} where
  toFun x := ⟨x.2.1, x.2.2.1⟩
  invFun e := ⟨inducedPattern permN e.1,
    ⟨e.1, inducedPattern_occurrence permN e.1 e.2⟩⟩
  left_inv := by
    rintro ⟨p, e, h⟩
    have hp := pattern_unique permN p e h
    dsimp
    cases hp
    rfl
  right_inv _ := rfl

private theorem sorted_comp {m n : ℕ} (e : Fin m → Fin n) (he : StrictMono e)
    (p : Equiv.Perm (Fin m)) : Tuple.sort (e ∘ p) = p.symm := by
  have h := Tuple.unique_monotone (Tuple.monotone_sort (e ∘ p))
    (show Monotone ((e ∘ p) ∘ p.symm) by
      simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using he.monotone)
  apply Equiv.ext
  intro i
  apply p.injective
  apply he.injective
  exact congrFun h i

private noncomputable def orderedInjectionEquiv (m n : ℕ) :
    (Fin m ↪ Fin n) ≃ ({e : Fin m → Fin n // StrictMono e} × Equiv.Perm (Fin m)) where
  toFun f := (⟨f ∘ Tuple.sort f,
    (Tuple.monotone_sort f).strictMono_of_injective (f.injective.comp (Tuple.sort f).injective)⟩,
      (Tuple.sort f).symm)
  invFun x := ⟨x.1.1 ∘ x.2, x.1.2.injective.comp x.2.injective⟩
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    simp
  right_inv := by
    rintro ⟨⟨e, he⟩, p⟩
    dsimp
    simp only [sorted_comp e he p, Equiv.symm_symm]
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp
    · rfl

private theorem patternWeight_sum {m n : ℕ} (permN : Equiv.Perm (Fin n))
    (w : Equiv.Perm (Fin m) → ℤ) :
    (∑ e : {e : Fin m → Fin n // StrictMono e}, w (inducedPattern permN e.1)) =
      ∑ p : Equiv.Perm (Fin m), (patternCount m n permN p : ℤ) * w p := by
  classical
  rw [← Fintype.sum_equiv (occurrenceEquiv m n permN)
    (fun x => w x.1) (fun e => w (inducedPattern permN e.1))
    (fun x => congrArg w (pattern_unique permN x.1 x.2.1 x.2.2))]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  simp [patternCount, Nat.card_eq_fintype_card]

private theorem injection_extension {m n : ℕ} (w : (Fin m ↪ Fin n) → ℤ) :
    (∑ f : Fin (m + 1) ↪ Fin n, w ((Equiv.embeddingFinSucc m (Fin n) f).1)) =
      (n - m : ℕ) * ∑ f : Fin m ↪ Fin n, w f := by
  classical
  rw [Fintype.sum_equiv (Equiv.embeddingFinSucc m (Fin n))
    (fun f => w ((Equiv.embeddingFinSucc m (Fin n) f).1))
    (fun f => w f.1) (fun _ => rfl), Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (∑ f : Fin m ↪ Fin n, (Fintype.card ↥((Set.range f)ᶜ) : ℤ) * w f) = _
  simp only [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, ← Finset.mul_sum]

private def pairScore {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if i < j then (if p i < p j then 1 else -1)
  else if j < i then (if p j < p i then 1 else -1) else 0

private theorem pairScore_self {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    pairScore p i i = 0 := by
  simp [pairScore]

private theorem pairScore_symm {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairScore p i j = pairScore p j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [pairScore, h, not_lt_of_ge h.le]
  · rfl
  · simp [pairScore, h, not_lt_of_ge h.le]

private theorem pairScore_sq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairScore p i j ^ 2 = if i = j then 0 else 1 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [pairScore, h, ite_true, h.ne, ite_false]
    split <;> norm_num
  · simp [pairScore]
  · simp only [pairScore, h, not_lt_of_ge h.le, ite_true, ite_false, h.ne']
    split <;> norm_num

private theorem pairScore_occurrence {m n : ℕ} (p : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin m)) (e : Fin m → Fin n)
    (h : IsPatternOccurrence m n p q e) (i j : Fin m) :
    pairScore p (e i) (e j) = pairScore q i j := by
  simp only [pairScore, h.1.lt_iff_lt, ← h.2 i j, ← h.2 j i]

private theorem injectionWeight_sum {m n : ℕ} (permN : Equiv.Perm (Fin n))
    (w : (Fin m ↪ Fin n) → ℤ) (v : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℤ)
    (hw : ∀ (e : {e : Fin m → Fin n // StrictMono e}) (p : Equiv.Perm (Fin m)),
      w ⟨e.1 ∘ p, e.2.injective.comp p.injective⟩ = v (inducedPattern permN e.1) p) :
    (∑ f : Fin m ↪ Fin n, w f) =
      ∑ q : Equiv.Perm (Fin m), (patternCount m n permN q : ℤ) * ∑ p, v q p := by
  classical
  rw [← (orderedInjectionEquiv m n).symm.sum_comp w]
  change (∑ x : {e : Fin m → Fin n // StrictMono e} × Equiv.Perm (Fin m),
    w ⟨x.1.1 ∘ x.2, x.1.2.injective.comp x.2.injective⟩) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hw]
  exact patternWeight_sum permN (fun q => ∑ p, v q p)

private theorem four_pair_sum :
    (∑ q : Equiv.Perm (Fin 4), ∑ p : Equiv.Perm (Fin 4), pairScore q (p 2) (p 3)) = 0 := by
  decide +kernel

private theorem four_triple_sum :
    (∑ q : Equiv.Perm (Fin 4), ∑ p : Equiv.Perm (Fin 4),
      pairScore q (p 1) (p 2) * pairScore q (p 1) (p 3)) = 64 := by
  decide +kernel

private theorem four_disjoint_sum :
    (∑ q : Equiv.Perm (Fin 4), ∑ p : Equiv.Perm (Fin 4),
      pairScore q (p 0) (p 1) * pairScore q (p 2) (p 3)) = 0 := by
  decide +kernel

private theorem sum_injections {m n : ℕ} (w : (Fin m → Fin n) → ℤ) :
    (∑ f : Fin m ↪ Fin n, w f) =
      ∑ f : Fin m → Fin n, if Function.Injective f then w f else 0 := by
  classical
  rw [← (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Fin n)).sum_comp
    (fun f => w f)]
  change (∑ f : {f : Fin m → Fin n // Function.Injective f}, w f.1) = _
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) w).symm

private theorem sum_functions_succ {m n : ℕ} (w : (Fin (m + 1) → Fin n) → ℤ) :
    (∑ f : Fin (m + 1) → Fin n, w f) =
      ∑ i : Fin n, ∑ f : Fin m → Fin n, w (Fin.cons i f) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)).sum_comp w,
    Fintype.sum_prod_type]
  rfl

private theorem tuple_three_injective {n : ℕ} (i j k : Fin n) :
    Function.Injective (![i, j, k] : Fin 3 → Fin n) ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  simp only [Function.Injective, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero]
  aesop

private theorem tuple_four_injective {n : ℕ} (i j k l : Fin n) :
    Function.Injective (![i, j, k, l] : Fin 4 → Fin n) ↔
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  simp only [Function.Injective, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero]
  aesop

private theorem tripleSum_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∑ f : Fin 3 ↪ Fin n, pairScore p (f 0) (f 1) * pairScore p (f 0) (f 2)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then pairScore p i j * pairScore p i k else 0 := by
  classical
  rw [sum_injections (fun f : Fin 3 → Fin n =>
    pairScore p (f 0) (f 1) * pairScore p (f 0) (f 2))]
  simp_rw [sum_functions_succ]
  have hz : (default : Fin 0 → Fin n) = ![] := Subsingleton.elim _ _
  simp only [Fintype.sum_unique, hz, Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons,
    tuple_three_injective, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

private theorem disjointSum_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∑ f : Fin 4 ↪ Fin n, pairScore p (f 0) (f 1) * pairScore p (f 2) (f 3)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
          pairScore p i j * pairScore p k l else 0 := by
  classical
  rw [sum_injections (fun f : Fin 4 → Fin n =>
    pairScore p (f 0) (f 1) * pairScore p (f 2) (f 3))]
  simp_rw [sum_functions_succ]
  have hz : (default : Fin 0 → Fin n) = ![] := Subsingleton.elim _ _
  simp only [Fintype.sum_unique, hz, Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons,
    tuple_four_injective, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private theorem square_term {n : ℕ} (p : Equiv.Perm (Fin n)) (i j k l : Fin n) :
    pairScore p i j * pairScore p k l =
      (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
        pairScore p i j * pairScore p k l else 0) +
      (if k = i then (if i ≠ j ∧ i ≠ l ∧ j ≠ l then
        pairScore p i j * pairScore p i l else 0) else 0) +
      (if l = i then (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        pairScore p i j * pairScore p i k else 0) else 0) +
      (if k = j then (if j ≠ i ∧ j ≠ l ∧ i ≠ l then
        pairScore p j i * pairScore p j l else 0) else 0) +
      (if l = j then (if j ≠ i ∧ j ≠ k ∧ i ≠ k then
        pairScore p j i * pairScore p j k else 0) else 0) +
      (if k = i then (if l = j then pairScore p i j ^ 2 else 0) else 0) +
      (if l = i then (if k = j then pairScore p i j ^ 2 else 0) else 0) := by
  by_cases hij : i = j
  · subst j
    simp [pairScore_self]
  by_cases hkl : k = l
  · subst l
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all [pairScore_self]
  by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;>
      simp_all [pairScore_symm, pow_two, eq_comm]

private theorem inversion_moment {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, pairScore p i j) ^ 2 =
      (∑ f : Fin 4 ↪ Fin n, pairScore p (f 0) (f 1) * pairScore p (f 2) (f 3)) +
      4 * (∑ f : Fin 3 ↪ Fin n, pairScore p (f 0) (f 1) * pairScore p (f 0) (f 2)) +
      2 * ∑ i : Fin n, ∑ j : Fin n, pairScore p i j ^ 2 := by
  classical
  rw [tripleSum_eq, disjointSum_eq]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then pairScore p i j * pairScore p j k else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then pairScore p i j * pairScore p i k else 0 := by
    rw [Finset.sum_comm]
    simp only [ne_comm, and_comm, pairScore_symm]
  conv_lhs =>
    rw [pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    enter [2, i, 2, j, 2, k, 2, l]
    rw [square_term]
  simp_rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [ne_comm, and_assoc, and_left_comm, and_comm, mul_comm, pairScore_symm]
  rw [hswap]
  ring

private theorem four_balanced_pair {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : IsPerfectlyMSymmetric 4 n p) :
    (∑ f : Fin 4 ↪ Fin n, pairScore p (f 2) (f 3)) = 0 := by
  classical
  have hw := injectionWeight_sum p (fun f : Fin 4 ↪ Fin n => pairScore p (f 2) (f 3))
    (fun q r => pairScore q (r 2) (r 3))
    (fun e r => pairScore_occurrence p (inducedPattern p e.1) e.1
      (inducedPattern_occurrence p e.1 e.2) (r 2) (r 3))
  simp_rw [h.2.2] at hw
  rw [← Finset.mul_sum, four_pair_sum, mul_zero] at hw
  exact hw

private theorem four_balanced_triple {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : IsPerfectlyMSymmetric 4 n p) :
    (∑ f : Fin 4 ↪ Fin n, pairScore p (f 1) (f 2) * pairScore p (f 1) (f 3)) =
      (Nat.factorial n / (Nat.factorial 4 ^ 2 * Nat.factorial (n - 4)) : ℕ) * 64 := by
  classical
  have hw := injectionWeight_sum p
    (fun f : Fin 4 ↪ Fin n => pairScore p (f 1) (f 2) * pairScore p (f 1) (f 3))
    (fun q r => pairScore q (r 1) (r 2) * pairScore q (r 1) (r 3)) (fun e r => by
      dsimp
      rw [pairScore_occurrence p _ _ (inducedPattern_occurrence p e.1 e.2),
        pairScore_occurrence p _ _ (inducedPattern_occurrence p e.1 e.2)])
  simp_rw [h.2.2] at hw
  rw [← Finset.mul_sum, four_triple_sum] at hw
  exact hw

private theorem four_balanced_disjoint {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : IsPerfectlyMSymmetric 4 n p) :
    (∑ f : Fin 4 ↪ Fin n, pairScore p (f 0) (f 1) * pairScore p (f 2) (f 3)) = 0 := by
  classical
  have hw := injectionWeight_sum p
    (fun f : Fin 4 ↪ Fin n => pairScore p (f 0) (f 1) * pairScore p (f 2) (f 3))
    (fun q r => pairScore q (r 0) (r 1) * pairScore q (r 2) (r 3)) (fun e r => by
      dsimp
      rw [pairScore_occurrence p _ _ (inducedPattern_occurrence p e.1 e.2),
        pairScore_occurrence p _ _ (inducedPattern_occurrence p e.1 e.2)])
  simp_rw [h.2.2] at hw
  rw [← Finset.mul_sum, four_disjoint_sum, mul_zero] at hw
  exact hw

private theorem pairSum_eq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∑ f : Fin 2 ↪ Fin n, pairScore p (f 0) (f 1)) =
      ∑ i : Fin n, ∑ j : Fin n, pairScore p i j := by
  classical
  rw [sum_injections (fun f : Fin 2 → Fin n => pairScore p (f 0) (f 1))]
  simp_rw [sum_functions_succ]
  have hz : (default : Fin 0 → Fin n) = ![] := Subsingleton.elim _ _
  simp only [Fintype.sum_unique, hz, Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons,
    Matrix.injective_pair_iff_ne, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [pairScore_self]
  · simp [hij]

private theorem balanced_pair_zero {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : IsPerfectlyMSymmetric 4 n p) : (∑ i : Fin n, ∑ j : Fin n, pairScore p i j) = 0 := by
  have h2 := injection_extension (fun f : Fin 2 ↪ Fin n => pairScore p (f 0) (f 1))
  have h3 := injection_extension (fun f : Fin 3 ↪ Fin n => pairScore p (f 1) (f 2))
  change (∑ f : Fin 3 ↪ Fin n, pairScore p (f 1) (f 2)) = _ at h2
  change (∑ f : Fin 4 ↪ Fin n, pairScore p (f 2) (f 3)) = _ at h3
  rw [four_balanced_pair p h, h2] at h3
  have hn2 : (n - 2 : ℕ) ≠ 0 := by have := h.2.1; omega
  have hn3 : (n - 3 : ℕ) ≠ 0 := by have := h.2.1; omega
  have hz := (mul_eq_zero.mp h3.symm).resolve_left (Int.natCast_ne_zero.mpr hn3)
  have hz' := (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn2)
  simpa only [pairSum_eq] using hz'

private theorem balanced_triple_nonneg {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : IsPerfectlyMSymmetric 4 n p) :
    0 ≤ (∑ f : Fin 3 ↪ Fin n, pairScore p (f 0) (f 1) * pairScore p (f 0) (f 2)) := by
  have he := injection_extension
    (fun f : Fin 3 ↪ Fin n => pairScore p (f 0) (f 1) * pairScore p (f 0) (f 2))
  change (∑ f : Fin 4 ↪ Fin n, pairScore p (f 1) (f 2) * pairScore p (f 1) (f 3)) = _ at he
  rw [four_balanced_triple p h] at he
  have hn : (0 : ℤ) < (n - 3 : ℕ) := by
    exact_mod_cast (show 0 < n - 3 by have := h.2.1; omega)
  apply nonneg_of_mul_nonneg_left _ hn
  rw [mul_comm, ← he]
  exact mul_nonneg (Int.natCast_nonneg _) (by decide)

private theorem squareSum_pos {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) :
    0 < ∑ i : Fin n, ∑ j : Fin n, pairScore p i j ^ 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  have hs := pairScore_sq p a b
  simp only [hab, ite_false] at hs
  have h1 := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    sq_nonneg (pairScore p a j)) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (f := fun i : Fin n => ∑ j : Fin n, pairScore p i j ^ 2)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_nonneg (fun j _ => sq_nonneg (pairScore p i j))) (Finset.mem_univ a)
  omega

private theorem no_four {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ¬ IsPerfectlyMSymmetric 4 n p := by
  intro h
  have hm := inversion_moment p
  rw [balanced_pair_zero p h, four_balanced_disjoint p h] at hm
  have ht := balanced_triple_nonneg p h
  have hs := squareSum_pos p (by have := h.2.1; omega)
  omega

/--
Resolved false: Refuted. Beniamini-Lavee-Linial Theorem 2: no k-balanced permutations exist for
k>=4 (every k-pattern occurring C(n,k)/k! times). In the Lean definition (m<=n, every m-pattern
count equals Nat floor of n!/(m!^2 (n-m)!)), counts over all m-patterns sum to C(n,m), so
equality with the floor forces divisibility. The definition is then exactly m-balanced (n=m is
excluded automatically). So for m=4 there is no witness and the universal
existence-and-infinitude claim is false. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: G. Beniamini, N. Lavee, N. Linial, How
balanced can permutations be?, Combinatorica (2024), https://arxiv.org/abs/2306.16954. Moved
from `OpenConjectures/Combinatorics/PerfectlyMSymmetricPermutations`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨n, p, hp⟩ := (h 4 (by decide)).1
  exact no_four p hp

end MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted
