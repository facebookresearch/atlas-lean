/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.RingTheory.PowerSeries.Exp
-- Reuse the largest-label cycle decomposition and its two weight identities.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
-- Normalization of coefficients and uniqueness for the first-order series equation.
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

/-!
# Excluding specified cycle lengths in the excedance series

Point at the cycle through the largest label. Excluding a length removes precisely its
one-cycle polynomial from the exponent; the remaining cycles still satisfy
the same exclusion. A singleton cycle is counted in the cycle weight, not discarded.
See [Rakotoson and Rakotondrajao, Corollary 67, equation (63),
p. 29](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=29).
-/

namespace MetaMathlibExt.ForbiddenCycles

open Equiv Finset PowerSeries

private abbrev Rest (n : ℕ) := Σ j : ↥(range (n + 1)),
  ↥((univ : Finset (Fin n)).powersetCard j.val) × (CircPerm (j.val + 1) × Perm (Fin (n - j.val)))

private noncomputable def join {n : ℕ} (v : Rest n) : Perm (Fin (n + 1)) :=
  joinChoice v.2.1 v.2.2.1.val v.2.2.2

private noncomputable def cut (n : ℕ) : Rest n ≃ Perm (Fin (n + 1)) := by
  refine Equiv.ofBijective join ⟨?_, ?_⟩
  · rintro ⟨j, t, p, q⟩ ⟨l, u, a, b⟩ h
    have lbl := joinChoice_label_injective t u p.val q a.val b p.property.2 a.property.2 h
    obtain rfl : j = l := Subtype.ext ((mem_powersetCard.mp t.property).2.symm.trans
      ((congrArg Finset.card lbl).trans (mem_powersetCard.mp u.property).2))
    obtain rfl : t = u := Subtype.ext lbl
    have pair := joinChoice_injective t p.val a.val q b h
    obtain rfl : p = a := Subtype.ext (congrArg Prod.fst pair)
    obtain rfl : q = b := congrArg Prod.snd pair
    rfl
  · intro σ
    have hp : 0 < cycleQuotientCount σ := Nat.card_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨⟨j, t, p, q⟩, he⟩ := joinCase_surjective n k ⟨σ, hk⟩
    exact ⟨⟨j, t, p, q.val⟩, congrArg Subtype.val he⟩

private abbrev okay (F : Finset ℕ) {m : ℕ} (p : Perm (Fin m)) :=
  ∀ i : Fin m, (univ.filter (p.SameCycle i)).card ∉ F

private lemma splice_okay {n a b : ℕ} (F : Finset ℕ) (s : Finset (Fin n))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Perm (Fin a)) (q : Perm (Fin b)) :
    okay F (spliceBlocks s ha hb p q) ↔ okay F p ∧ okay F q := by
  have orbit {m : ℕ} (σ : Perm (Fin m)) (i : Fin m) :
      univ.filter (σ.SameCycle i) = orbitFinset σ i := by ext y; simp [mem_orbitFinset]
  simp only [okay, orbit]
  have hl (x) := congrArg Finset.card (spliceBlocks_orbit_left s ha hb p q x)
  have hr (x) := congrArg Finset.card (spliceBlocks_orbit_right s ha hb p q x)
  simp only [card_map] at hl hr
  constructor
  · exact fun h => ⟨fun x => hl x ▸ h _, fun x => hr x ▸ h _⟩
  · rintro ⟨hp, hq⟩ x
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
      rw [← hl]; exact hp y
    · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
      rw [← hr]; exact hq y

private lemma join_okay {n j : ℕ} (F : Finset ℕ) (t : ↥((univ : Finset (Fin n)).powersetCard j))
    (p : CircPerm (j + 1)) (q : Perm (Fin (n - j))) :
    okay F (joinChoice t p.val q) ↔ j + 1 ∉ F ∧ okay F q := by
  unfold joinChoice; rw [splice_okay]; simp [okay, p.property.2]

variable {R : Type*} [CommRing R]

private noncomputable abbrev wt (F : Finset ℕ) (x q : R) {n : ℕ} (σ : Perm (Fin n)) :=
  if okay F σ then x ^ excedanceCount n σ * q ^ cycleQuotientCount σ else 0
private noncomputable abbrev total (F : Finset ℕ) (x q : R) (n : ℕ) := ∑ σ, wt F x q (n := n) σ
private noncomputable abbrev circular (F : Finset ℕ) (x q : R) (m : ℕ) :=
  ∑ p : CircPerm m, if m ∈ F then 0 else x ^ excedanceCount m p.val * q

-- For a fixed block of labels, the weighted sum factors because the two relabelings
-- preserve excedances and the distinguished cycle contributes exactly one factor q.
private lemma parts (F : Finset ℕ) (x q : R) {n j : ℕ}
    (t : ↥((univ : Finset (Fin n)).powersetCard j)) :
    (∑ pq : CircPerm (j + 1) × Perm (Fin (n - j)), wt F x q (joinChoice t pq.1.val pq.2)) =
      circular F x q (j + 1) * total F x q (n - j) := by
  rw [Fintype.sum_prod_type, circular, total, Fintype.sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun b _ => ?_
  simp only [wt, join_okay F t p, joinChoice_excedances,
    joinChoice_cycles t p.val b p.property.2 rfl, pow_add, pow_one]
  split_ifs <;> simp_all; ring

private lemma pointed (F : Finset ℕ) (x q : R) (n : ℕ) : total F x q (n + 1) =
    ∑ j ∈ range (n + 1), (n.choose j : R) * (circular F x q (j + 1) * total F x q (n - j)) := by
  unfold total
  rw [← (cut n).sum_comp (wt F x q), Fintype.sum_sigma]
  conv_rhs => rw [← sum_coe_sort]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  change (∑ t : ↥((univ : Finset (Fin n)).powersetCard j.val),
    ∑ pq : CircPerm (j.val + 1) × Perm (Fin (n - j.val)), wt F x q (joinChoice t pq.1.val pq.2)) = _
  simp only [parts, sum_const, card_univ, Fintype.card_coe, card_powersetCard, Fintype.card_fin,
    nsmul_eq_mul]

variable [Algebra ℚ R]

private noncomputable abbrev A (F : Finset ℕ) (x q : R) :=
  permExcedanceCycleEGF (fun _ σ => okay F σ) x q
private noncomputable abbrev H (F : Finset ℕ) (x q : R) := PowerSeries.mk fun n =>
  ((n.factorial : ℚ)⁻¹) • circular F x q n
private noncomputable abbrev monomial (x : R) (r : ℕ) :=
  C (((r.factorial : ℚ)⁻¹) • (x * ∑ σ : Perm (Fin (r - 1)), x ^ excedanceCount _ σ)) * X ^ r

private lemma coeff_A (F : Finset ℕ) (x q : R) (n : ℕ) : coeff n (A F x q) =
    ((n.factorial : ℚ)⁻¹) • total F x q n := by
  rw [coeff_permExcedanceCycleEGF]; simp only [total, wt, sum_filter]

private lemma ode (F : Finset ℕ) (x q : R) : derivative (A F x q) =
    derivative (H F x q) * A F x q := by
  ext n
  rw [coeff_derivative, coeff_A, factorial_succ_weight, pointed, smul_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_derivative, H, coeff_mk, factorial_succ_weight, coeff_A,
    factorial_choose_weight n j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_assoc]

omit [Algebra ℚ R] in
private lemma atom_empty (x q : R) (n : ℕ) : circular ∅ x q n =
    (∑ p ∈ univ.filter (fun σ : Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j),
      x ^ excedanceCount n p) * q := by
  simp only [circular, notMem_empty, ite_false, ← sum_mul]
  congr 1
  exact (sum_subtype (univ.filter (fun σ : Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j))
    (fun _ => by simp) (fun σ => x ^ excedanceCount n σ)).symm

private lemma monomial_coeff (x q : R) (n r : ℕ) (hr : 2 ≤ r) :
    q * coeff n (monomial x r) = if n = r then coeff n (H ∅ x q) else 0 := by
  rw [show monomial x r = _ from (circularRCyclePermEGF_eq x r hr).symm,
    coeff_permExcedanceCycleEGF]
  by_cases hn : n = r
  · subst r; simp only [and_true, one_pow, mul_one, ite_true, H, coeff_mk, atom_empty]
    simp only [Algebra.smul_def]; ring
  · simp [hn]

private lemma atom_split (F : Finset ℕ) (hF : ∀ r ∈ F, 2 ≤ r) (x q : R) :
    H F x q + C q * ∑ r ∈ F, monomial x r = H ∅ x q := by
  ext n
  rw [map_add, coeff_C_mul, map_sum, mul_sum]
  rw [sum_congr rfl (fun r hr => monomial_coeff x q n r (hF r hr))]
  by_cases hn : n ∈ F
  · simp [H, circular, hn, sum_ite_eq]
  · simp [H, circular, hn, sum_ite_eq]

private lemma all_cycles (x q : R) : A ∅ x q = permExcedanceCycleEGF (fun _ _ => True) x q := by
  ext n; simp [A, coeff_permExcedanceCycleEGF, okay]

private lemma formula (F : Finset ℕ) (hF : ∀ r ∈ F, 2 ≤ r) (x q : R) : A F x q =
    A ∅ x q * subst (-(C q * ∑ r ∈ F, monomial x r)) (exp R) := by
  let B := C q * ∑ r ∈ F, monomial x r
  have h0 : constantCoeff B = 0 := by
    have z (r : ℕ) (hr : r ∈ F) : constantCoeff (monomial x r) = 0 := by
      have hne : r ≠ 0 := by have := hF r hr; omega
      simp [monomial, hne]
    rw [show B = _ from rfl, map_mul, map_sum, sum_eq_zero z, mul_zero]
  have hs : HasSubst (-B) := .of_constantCoeff_zero' (by simp [h0])
  let E := subst (-B) (exp R)
  have dE : derivative E = -(E * derivative B) := by
    dsimp only [E]; rw [derivative_subst hs, derivative_exp, map_neg, mul_neg]
  have rel : derivative (H F x q) + derivative B = derivative (H ∅ x q) := by
    rw [← map_add]; exact congrArg derivative (atom_split F hF x q)
  apply eq_of_linear_derivative (derivative (H F x q)) _ _ (ode F x q)
  · change derivative (A ∅ x q * E) = _ * (A ∅ x q * E)
    rw [Derivation.leibniz, ode, dE, ← rel]; simp only [smul_eq_mul]; ring
  · have init (G : Finset ℕ) : constantCoeff (A G x q) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
      have he : excedanceCount 0 (1 : Perm (Fin 0)) = 0 := by decide
      have hc : cycleQuotientCount (1 : Perm (Fin 0)) = 0 := by rw [cycleQuotientCount_eq]; simp
      simp [Finset.univ_unique, hc, he]
    have hE : constantCoeff E = 1 := by
      change constantCoeff (subst (-B) (exp R)) = _
      rw [constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero (show constantCoeff (-B) = 0 by simp [h0]),
        constantCoeff_exp,
        map_one]
    change constantCoeff (A F x q) = constantCoeff (A ∅ x q * E)
    rw [map_mul, init, init, hE, mul_one]

end MetaMathlibExt.ForbiddenCycles

namespace MetaMathlibExt

open ForbiddenCycles in
/-- **Permutations avoiding a prescribed set of cycle lengths.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, and let $\mathcal{R}$ be a finite set of integers, each at
least $2$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices $i$
with $\sigma(i) > i$) and $c(\sigma)$ its number of cycles, fixed points included; for
$j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over all permutations $\sigma$ of
$j$ objects; and let $A(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$,
summed over all permutations $\sigma$ of $n$ objects. Then in $R[[u]]$
$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n! =
A(q,x,u) \exp\big(-q x \sum_{r \in \mathcal{R}} A_{r-1}(x)\,u^r/r!\big)$, where the inner sum on
the left runs over the permutations $\sigma$ of $n$ objects none of whose cycles has length in
$\mathcal{R}$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 67 (`jis-2025-25.5.7-cor-67`). -/
public theorem cycleLengthsNotInEGF_q_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (ℛ : Finset ℕ) (hℛ : ∀ r ∈ ℛ, 2 ≤ r) :
    permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∉ ℛ) x q =
      permExcedanceCycleEGF (fun _ _ => True) x q *
        PowerSeries.subst
          (-(PowerSeries.C q * ∑ r ∈ ℛ,
            PowerSeries.C (((r.factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
              PowerSeries.X ^ r))
          (PowerSeries.exp R) := by
  simpa only [all_cycles] using formula ℛ hℛ x q

end MetaMathlibExt
