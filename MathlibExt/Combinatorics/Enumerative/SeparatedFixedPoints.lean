/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SeparatedCycleCancellation
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Fin

/-!
# Forbidding fixed points outside the separated initial labels

Forbid fixed points one label at a time. The contribution removed at each step is the
sum in one smaller size, multiplied by the weight of a singleton cycle. Deleting the
newly forbidden label in increasing order preserves all excedances and fixes the labels
tested in the previous step. This gives the signed sum of Rakotoson and Rakotondrajao,
[Corollary 60, p. 27](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=27).
-/

namespace MetaMathlibExt.SeparatedFixedPoints

open Finset Equiv

private abbrev lift {n : ℕ} (a : Fin (n + 1)) (π : Perm (Fin n)) :=
  π.extendDomain (finSuccAboveEquiv a)

private lemma lift_self {n : ℕ} (a : Fin (n + 1)) (π : Perm (Fin n)) : lift a π a = a :=
  π.extendDomain_apply_not_subtype _ (not_not_intro rfl)

private lemma lift_skip {n : ℕ} (a : Fin (n + 1)) (π : Perm (Fin n)) (i : Fin n) :
    lift a π (a.succAbove i) = a.succAbove (π i) := π.extendDomain_apply_image _ _

private noncomputable def fixedEquiv {n : ℕ} (a : Fin (n + 1)) :
    Perm (Fin n) ≃ {σ : Perm (Fin (n + 1)) // σ a = a} := by
  let e := finSuccAboveEquiv a
  refine Equiv.ofBijective (fun π ↦ ⟨lift a π, lift_self a π⟩) ⟨?_, ?_⟩
  · intro π τ h
    exact (Perm.extendDomainHom_injective e) (congrArg Subtype.val h)
  · rintro ⟨σ, hσ⟩
    obtain ⟨u, hu⟩ : σ ∈ (Perm.ofSubtype : Perm {i : Fin (n + 1) // i ≠ a} →* Perm _).range :=
      Perm.mem_range_ofSubtype_iff.mpr (by
        intro i hi; change i ≠ a; rintro rfl; exact (Perm.mem_support.mp hi) hσ)
    refine ⟨e.permCongr.symm u, Subtype.ext ?_⟩
    change Perm.ofSubtype (e.permCongr (e.permCongr.symm u)) = σ
    rw [e.permCongr.apply_symm_apply]; exact hu

private abbrev good {n : ℕ} (s k : ℕ) (σ : Perm (Fin n)) :=
  FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, s ≤ i.val → i.val < s + k → σ i ≠ i

-- Only indices below the deleted label have been tested. Those indices retain their
-- numerical values under the order-preserving relabeling of the complement.
private lemma good_lift {n s k : ℕ} (a : Fin (n + 1)) (ha : a.val = s + k)
    (π : Perm (Fin n)) : good s k (lift a π) ↔ good s k π := by
  have before (i : Fin n) (hi : i.val < s + k) : a.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt a i (show i.val < a.val by omega)
  have value (i : Fin n) (hi : (a.succAbove i).val < s + k) : (a.succAbove i).val = i.val := by
    have hp : a.succAbove i < a := by change _ < a.val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ ((Fin.succAbove_lt_iff_castSucc_lt a i).mp hp)]; rfl
  have same (i j : Fin n) : (lift a π).SameCycle (a.succAbove i) (a.succAbove j) ↔
      π.SameCycle i j := Perm.sameCycle_extendDomain
  constructor
  · rintro ⟨sep, fix⟩; constructor
    · intro i j hi hj h
      apply a.succAbove_right_injective
      exact sep _ _ (by rw [before i (by omega)]; exact hi)
        (by rw [before j (by omega)]; exact hj) ((same i j).mpr h)
    · intro i hi hj e
      exact fix (a.succAbove i) (by rw [before i hj]; exact hi) (by rw [before i hj]; exact hj)
        (by rw [lift_skip, e])
  · rintro ⟨sep, fix⟩; constructor
    · intro i j
      refine Fin.succAboveCases a ?_ (fun u ↦ ?_) i <;> clear i
      · intro h; omega
      · refine Fin.succAboveCases a ?_ (fun v ↦ ?_) j <;> clear j
        · intro _ h; omega
        · intro hu hv h
          exact congrArg a.succAbove (sep u v (by rw [← value u (by omega)]; exact hu)
            (by rw [← value v (by omega)]; exact hv) ((same u v).mp h))
    · intro i
      refine Fin.succAboveCases a ?_ (fun j ↦ ?_) i
      · intro _ h; omega
      · intro hj hlt hf
        have v := value j hlt
        exact fix j (by omega) (by omega)
          (a.succAbove_right_injective ((lift_skip a π j).symm.trans hf))

variable {R : Type*} [CommRing R]

private noncomputable abbrev wt (x q : R) {n : ℕ} (σ : Perm (Fin n)) :=
  x ^ excedanceCount n σ * q ^ cycleQuotientCount σ

private lemma wt_lift {n : ℕ} (x q : R) (a : Fin (n + 1)) (π : Perm (Fin n)) :
    wt x q (lift a π) = q * wt x q π := by
  have hE : excedanceCount _ (lift a π) = excedanceCount _ π := by
    rw [excedanceCount_eq_sum, excedanceCount_eq_sum, Fin.sum_univ_succAbove _ a]
    simp only [lift_self, lt_self_iff_false, ite_false, zero_add, lift_skip,
      Fin.succAbove_lt_succAbove_iff]
  have hC : cycleQuotientCount (lift a π) = cycleQuotientCount π + 1 := by
    rw [cycleQuotientCount_eq, cycleQuotientCount_eq, Perm.card_fixedPoints, Perm.card_fixedPoints]
    simp only [lift, Perm.cycleType_extendDomain, Fintype.card_fin]
    have := π.sum_cycleType_le; simp only [Fintype.card_fin] at this; omega
  simp only [wt, hE, hC, pow_succ]; ring

private noncomputable abbrev total (x q : R) (s k n : ℕ) :=
  ∑ σ : Perm (Fin n), if good s k σ then wt x q σ else 0

/-- **Partial fixed-point exclusion sum.** The first $s$ labels must be in distinct cycles.
Forbid fixed points among the next $k$ labels, leaving later labels unrestricted. In size $n$,
weight each eligible permutation by $x$ per excedance and $q$ per cycle, including singletons.

Source: Rakotoson and Rakotondrajao, [§7, Table 6 and (57), pp. 25–26](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=25),
for the fully restricted family. Here the restriction can stop before the final label. -/
@[expose] public noncomputable def partialSum (x q : R) (s k n : ℕ) : R := by
  classical
  exact ∑ σ : Perm (Fin n), if FirstPointsInDistinctCycles s n σ ∧
    (∀ i : Fin n, s ≤ i.val → i.val < s + k → σ i ≠ i) then
      x ^ excedanceCount n σ * q ^ cycleQuotientCount σ else 0

/-- **Excluding one more fixed label.** Once the first $s$ labels are separated and the next
$k$ are forbidden to be fixed, also forbid label $s+k$. The new sum on $n+1$ labels is the
old sum minus $q$ times the old sum on $n$ labels: deleting a forbidden singleton costs one
cycle and preserves all excedances. Both $x$ and $q$ are arbitrary commutative-ring elements.

Source: derived here by insertion and removal of an order-preservingly relabelled singleton,
for the family in Rakotoson and Rakotondrajao, [§7, Corollaries 60–61, p. 27](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=27). -/
public theorem partialSum_succ (x q : R) {s k n : ℕ} (hk : s + k ≤ n) :
    partialSum x q s (k + 1) (n + 1) = partialSum x q s k (n + 1) - q * partialSum x q s k n := by
  change total x q s (k + 1) (n + 1) = total x q s k (n + 1) - q * total x q s k n
  classical
  let a : Fin (n + 1) := ⟨s + k, by omega⟩
  have next (σ : Perm (Fin (n + 1))) : good s (k + 1) σ ↔ good s k σ ∧ σ a ≠ a := by
    constructor
    · rintro ⟨sep, h⟩
      exact ⟨⟨sep, fun i hi hj ↦ h i hi (by omega)⟩, h a (by simp [a]) (by simp [a])⟩
    · rintro ⟨⟨sep, h⟩, ha⟩
      refine ⟨sep, fun i hi hj ↦ ?_⟩
      by_cases e : i = a
      · simpa [e] using ha
      · have ne : i.val ≠ s + k := fun h ↦ e (Fin.ext h)
        exact h i hi (by omega)
  let f (σ : Perm (Fin (n + 1))) := if good s k σ then wt x q σ else 0
  have fixed : (∑ σ : {σ : Perm (Fin (n + 1)) // σ a = a}, f σ.val) =
      q * total x q s k n := by
    rw [← (fixedEquiv a).sum_comp, total, mul_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    change (if good s k (lift a π) then wt x q (lift a π) else 0) = _
    simp only [good_lift a rfl, wt_lift, mul_ite, mul_zero]
  have nonfixed : (∑ σ : {σ : Perm (Fin (n + 1)) // ¬ σ a = a}, f σ.val) =
      total x q s (k + 1) (n + 1) := by
    rw [← sum_subtype (univ.filter (fun σ : Perm (Fin (n + 1)) ↦ σ a ≠ a))
      (fun _ ↦ by simp) f, sum_filter]
    apply sum_congr rfl; intro σ _; simp only [f, next]; split_ifs <;> tauto
  have eq := Fintype.sum_subtype_add_sum_subtype (fun σ : Perm (Fin (n + 1)) ↦ σ a = a) f
  rw [fixed, nonfixed] at eq
  change _ = ∑ σ, f σ at eq
  change _ = (∑ σ, f σ) - _
  rw [← eq]; abel

-- k trailing labels have been tested; d labels are still free. Each new test
-- replaces one factor (x - 1) by x without introducing division.
private lemma closed (x : R) (s k d : ℕ) : total x (-(s : R)) s k (s + k + d) =
    (-1) ^ s * (s : R) ^ (s + k + d) * x ^ k * (x - 1) ^ d := by
  induction k generalizing d with
  | zero =>
    have h := firstPoints_excedance_cycle_sum_neg x d s
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [Nat.add_comm s d]
    have ok (σ : Perm (Fin (d + s))) : good s 0 σ ↔ FirstPointsInDistinctCycles s _ σ :=
      ⟨And.left, fun h ↦ ⟨h, fun i hi hj ↦ by omega⟩⟩
    simpa only [total, ok, wt, ← sum_filter] using h
  | succ k ih =>
    have hn : s + (k + 1) + d = (s + k + d) + 1 := by omega
    have step : total x (-(s : R)) s (k + 1) (s + k + d + 1) =
        total x (-(s : R)) s k (s + k + d + 1) -
          (-(s : R)) * total x (-(s : R)) s k (s + k + d) :=
      partialSum_succ x (-(s : R)) (by omega)
    rw [hn, step, neg_mul, sub_neg_eq_add, ← show s + k + (d + 1) = s + k + d + 1 by omega,
      ih (d + 1), ih d, pow_succ x, pow_succ (x - 1),
      show s + k + (d + 1) = s + k + d + 1 by omega, pow_succ (s : R)]
    ring

end MetaMathlibExt.SeparatedFixedPoints

namespace MetaMathlibExt

open SeparatedFixedPoints Finset in
/-- **Signed excedance–cycle sum over s-fixed-points permutations, cycle weight -s.** Let $R$ be a
commutative ring, $x \in R$, and $s \le n$ natural numbers. Call a permutation $\sigma$ of
$\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$ is less than
$s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write $e(\sigma)$
for the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles of $\sigma$,
fixed points included. Then, summing over the $s$-fixed-points permutations of
$\{0, \dots, n-1\}$,
$$\sum_{\sigma} x^{e(\sigma)} (-s)^{c(\sigma)} = (-1)^s s^n x^{n-s}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 60 (`jis-2025-25.5.7-cor-60`). -/
public theorem fixedPointsPerm_excedance_cycle_sum_neg {R : Type*} [CommRing R] (x : R)
    (n s : ℕ) (hn : s ≤ n) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ),
        x ^ excedanceCount n σ * (-(s : R)) ^ cycleQuotientCount σ =
      (-1) ^ s * (s : R) ^ n * x ^ (n - s) := by
  have eq (σ : Equiv.Perm (Fin n)) :
      (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ ↔
        good s (n - s) σ := by
    constructor
    · rintro ⟨h, sep⟩; exact ⟨sep, fun i hi _ e ↦ (Nat.not_lt_of_ge hi) (h i e)⟩
    · rintro ⟨sep, h⟩; refine ⟨fun i e ↦ ?_, sep⟩
      by_contra! hi; exact h i hi (by have := i.isLt; omega) e
  have h := closed x s (n - s) 0
  rw [Nat.add_zero, Nat.add_sub_of_le hn, pow_zero, mul_one] at h
  simpa only [eq, total, wt, sum_filter] using h

end MetaMathlibExt
