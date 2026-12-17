/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.RingTheory.PowerSeries.Exp
-- Use the marked-cycle bijection and its behavior under ordered relabeling.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
-- The orbit-size test for the cutoff and the two factorial normalization lemmas.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# Counting bounded-length cycles by number of cycles and excedances

Mark the cycle containing the largest label. A length bound on the joined permutation
holds exactly when it holds on this cycle and the remaining permutation. Thus marking a
label gives a differential recurrence from the layer with $k+1$ cycles to the layer with
$k$ cycles. Its solution is the divided power of the bounded one-cycle series, as in
[Rakotoson and Rakotondrajao, Theorem 14, equation (17),
p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=9).
-/

namespace MetaMathlibExt.BoundedCycleLayers

open Finset Equiv PowerSeries

-- Use a predicate on each cycle length; the old layer theorem takes the upper-bound predicate.
private abbrev allowed (P : ℕ → Prop) {n : ℕ} (p : Perm (Fin n)) :=
  ∀ i : Fin n, P (univ.filter (p.SameCycle i)).card

private lemma allowed_splice {n a b : ℕ} (P : ℕ → Prop) (s : Finset (Fin n)) (ha : s.card = a)
    (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) :
    allowed P (spliceBlocks s ha hb p q) ↔ allowed P p ∧ allowed P q := by
  have orbits {m : ℕ} (σ : Perm (Fin m)) (i : Fin m) :
      univ.filter (σ.SameCycle i) = orbitFinset σ i := by ext y; simp [mem_orbitFinset]
  simp only [allowed, orbits]
  have hl (x) := congrArg Finset.card (spliceBlocks_orbit_left s ha hb p q x)
  have hr (x) := congrArg Finset.card (spliceBlocks_orbit_right s ha hb p q x)
  simp only [card_map] at hl hr
  constructor
  · exact fun h => ⟨fun x => hl x ▸ h _, fun x => hr x ▸ h _⟩
  · rintro ⟨hp, hq⟩ x
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
      exact hl y ▸ hp y
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
      exact hr y ▸ hq y

private lemma allowed_join {n j : ℕ} (P : ℕ → Prop) (t : ↥((univ : Finset (Fin n)).powersetCard j))
    (p : CircPerm (j + 1)) (q : Perm (Fin (n - j))) :
    allowed P (joinChoice t p.val q) ↔ P (j + 1) ∧ allowed P q := by
  unfold joinChoice
  rw [allowed_splice]
  apply and_congr_left'; rw [allowed]
  simp [p.property.2]

variable {R : Type*} [CommRing R] (x : R) (P : ℕ → Prop) [DecidablePred P]

private noncomputable abbrev keep {n : ℕ} (σ : Perm (Fin n)) : R :=
  if allowed P σ then x ^ excedanceCount n σ else 0

private noncomputable abbrev layerSum (n k : ℕ) : R :=
  ∑ σ : KCycPerm n k, keep x P σ.val

private noncomputable abbrev atomSum (n : ℕ) : R :=
  ∑ σ : CircPerm n, if P n then x ^ excedanceCount n σ.val else 0

private lemma joined_weight {n j k : ℕ}
    (t : ↥((univ : Finset (Fin n)).powersetCard j)) (p : CircPerm (j + 1))
    (q : KCycPerm (n - j) k) : keep x P (joinChoice t p.val q.val) =
      (if P (j + 1) then x ^ excedanceCount (j + 1) p.val else 0) * keep x P q.val := by
  simp only [keep, allowed_join P t p, joinChoice_excedances, pow_add]
  split_ifs <;> simp_all

private lemma pair_sum {n j k : ℕ}
    (t : ↥((univ : Finset (Fin n)).powersetCard j)) :
    (∑ pq : CircPerm (j + 1) × KCycPerm (n - j) k, keep x P (joinChoice t pq.1.val pq.2.val)) =
      atomSum x P (j + 1) * layerSum x P (n - j) k := by
  rw [Fintype.sum_prod_type]
  simp only [joined_weight]
  exact (Fintype.sum_mul_sum _ _).symm

private lemma pointing (n k : ℕ) : layerSum x P (n + 1) (k + 1) =
    ∑ j ∈ range (n + 1), (n.choose j : R) * (atomSum x P (j + 1) * layerSum x P (n - j) k) := by
  classical
  change (∑ σ : KCycPerm (n + 1) (k + 1), keep x P σ.val) = _
  rw [← (joinEquiv n k).sum_comp (fun σ => keep x P σ.val), Fintype.sum_sigma]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply sum_congr rfl; intro j _
  rw [Fintype.sum_prod_type]
  change (∑ t : ↥((univ : Finset (Fin n)).powersetCard j.val),
    ∑ pq : CircPerm (j.val + 1) × KCycPerm (n - j.val) k, keep x P (joinChoice t pq.1.val pq.2.val))
    = _
  simp only [pair_sum, sum_const, card_univ, Fintype.card_coe, card_powersetCard, Fintype.card_fin,
    nsmul_eq_mul]

variable [Algebra ℚ R]

private noncomputable abbrev layer (k : ℕ) := permExcedanceCycleEGF
  (fun _ σ => allowed P σ ∧ cycleQuotientCount σ = k) x 1
private noncomputable abbrev atom := permExcedanceCycleEGF
  (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ P n) x 1

private lemma coeff_layer (n k : ℕ) : coeff n (layer x P k) =
    ((n.factorial : ℚ)⁻¹) • layerSum x P n k := by
  rw [coeff_permExcedanceCycleEGF]
  congr 1
  let s := univ.filter (fun σ : Perm (Fin n) => cycleQuotientCount σ = k)
  have hs (σ : Perm (Fin n)) : σ ∈ s ↔ cycleQuotientCount σ = k := by simp [s]
  rw [layerSum, ← sum_subtype s hs (keep x P)]
  simp only [keep, one_pow, mul_one, ← sum_filter, s, filter_filter, and_comm]

private lemma coeff_atom (n : ℕ) : coeff n (atom x P) =
    ((n.factorial : ℚ)⁻¹) • atomSum x P n := by
  rw [coeff_permExcedanceCycleEGF]
  congr 1
  let s := univ.filter (fun σ : Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j)
  have hs (σ : Perm (Fin n)) : σ ∈ s ↔ 0 < n ∧ ∀ i j, σ.SameCycle i j := by simp [s]
  rw [atomSum, ← sum_subtype s hs (fun σ => if P n then x ^ excedanceCount n σ else 0)]
  simp only [one_pow, mul_one, ← sum_filter, s, filter_filter]

private lemma derivative_layer (k : ℕ) : derivative (layer x P (k + 1)) =
    derivative (atom x P) * layer x P k := by
  ext n
  rw [coeff_derivative, coeff_layer, factorial_succ_weight, pointing, smul_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro j hj
  rw [coeff_derivative, coeff_atom, factorial_succ_weight, coeff_layer,
    factorial_choose_weight n j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_assoc]

private lemma zero_iff {n : ℕ} (σ : Perm (Fin n)) : cycleQuotientCount σ = 0 ↔ n = 0 := by
  cases n with
  | zero =>
    have e : σ = 1 := Subsingleton.elim _ _
    simp [e, cycleQuotientCount_eq]
  | succ n =>
    have hp : 0 < cycleQuotientCount σ := Nat.card_pos
    omega

private lemma layer_zero : layer x P 0 = 1 := by
  rw [← permEGF_zeroCycles x]; ext n
  have hi (σ : Perm (Fin n)) : allowed P σ ∧ cycleQuotientCount σ = 0 ↔
      cycleQuotientCount σ = 0 := by
    rw [and_iff_right_iff_imp]; intro h; obtain rfl := (zero_iff σ).mp h
    exact fun i => Fin.elim0 i
  simp only [layer, coeff_permExcedanceCycleEGF, hi]

private lemma divided_power (k : ℕ) : layer x P k =
    ((k.factorial : ℚ)⁻¹) • atom x P ^ k := by
  induction k with
  | zero => simpa using layer_zero x P
  | succ k ih =>
    have := HasUniqueDiv.of_module_rat R
    apply derivative.ext
    · rw [derivative_layer, ih, map_rat_smul (derivative (R := R)), derivative_pow,
        Nat.add_sub_cancel]
      have hfactor := factorial_succ_weight (R := PowerSeries R) k
        (atom x P ^ k * derivative (atom x P))
      simp only [Algebra.smul_def] at hfactor ⊢
      push_cast
      linear_combination -hfactor
    · have e (σ : Perm (Fin 0)) : cycleQuotientCount σ = 0 := (zero_iff σ).mpr rfl
      have a0 : constantCoeff (atom x P) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]; simp
      rw [constantCoeff_smul, map_pow, a0, zero_pow (Nat.succ_ne_zero _), smul_zero,
        ← coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
      simp [e]

end MetaMathlibExt.BoundedCycleLayers

namespace MetaMathlibExt

open BoundedCycleLayers PowerSeries in
/-- **Generating function of permutations with cycle lengths at most $r$ and $k$ cycles.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, k$ be natural numbers with
$r \ge 2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of
excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed
points included, and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let $A^{r-}_k(x,u)$ be the same series with the inner sum restricted to
those $\sigma$ with $c(\sigma) = k$. Then
$$A^{r-}_k(x,u) = \frac{1}{k!}\Big(u + x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\Big)^k,$$
and $A^{r-}_k(x,u) = L^k/k!$ for every $L \in R[[u]]$ with zero constant term and
$\exp(L) = A^{r-}(x,u)$, where $\exp$ of a series with zero constant term is its substitution
into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 14 (`jis-2025-25.5.7-thm-14`). -/
public theorem rMinusAssociatedPermEGF_cycleCount_eq {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (r k : ℕ) (hr : 2 ≤ r) :
    (∀ L : PowerSeries R, PowerSeries.constantCoeff L = 0 →
      PowerSeries.subst L (PowerSeries.exp R) =
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 →
      permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) • L ^ k) ∧
    permExcedanceCycleEGF
        (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) •
        (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1)) ^ k := by
  let B := atom x (· ≤ r)
  have poly := circularRMinusPermEGF_eq x r (by omega)
  have b0 : constantCoeff B = 0 := by simp [B, poly]
  have expB : subst B (exp R) = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 := by
    rw [rMinusAssociatedPermEGF_eq_exp x r hr, ← poly]
  have cut : layer x (· ≤ r) k = permExcedanceCycleEGF
      (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 := by
    ext n; simp only [layer, coeff_permExcedanceCycleEGF, isRMinus_iff, allowed]
  have layers := cut.symm.trans (divided_power x (· ≤ r) k)
  constructor
  · intro L h0 hL
    have eq : L = B := (logOf_subst_exp L h0).symm.trans
      (by rw [hL, ← expB, logOf_subst_exp B b0])
    rw [eq]; exact layers
  · simpa only [← poly] using layers

end MetaMathlibExt
