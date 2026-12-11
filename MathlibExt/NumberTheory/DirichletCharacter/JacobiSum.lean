/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Jacobi sums of Dirichlet characters

For Dirichlet characters $\chi_1, \chi_2$ modulo $N$, the Jacobi sum is
$J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$ (Mathlib's `jacobiSum` on
`ZMod N`), and the Gauss sum attached to an additive character $\psi$ of $\mathbb{Z}/N\mathbb{Z}$
is $G(\chi, \psi) = \sum_{a \bmod N} \chi(a) \psi(a)$ (Mathlib's `gaussSum`). This file proves
the relation between them when $\chi_1 \chi_2$ is primitive, the absolute value of
$J(\chi_1, \chi_2)$ when $\chi_1$, $\chi_2$ and $\chi_1 \chi_2$ are primitive, and the values of
$J(1, 1)$, $J(\chi, 1)$, $J(1, \chi)$ and $J(\chi, \chi^{-1})$ for primitive $\chi$.

## Main results

* `DirichletCharacter.gaussSum_mul_gaussSum_eq_jacobiSum_mul_gaussSum`:
  $G(\chi_1, \psi) G(\chi_2, \psi) = J(\chi_1, \chi_2) G(\chi_1 \chi_2, \psi)$ when
  $\chi_1 \chi_2$ is primitive.
* `DirichletCharacter.norm_jacobiSum`: $|J(\chi_1, \chi_2)| = \sqrt{N}$ when $\chi_1$,
  $\chi_2$ and $\chi_1 \chi_2$ are primitive.
* `DirichletCharacter.jacobiSum_one_one`: $J(1, 1) = N \prod_{p \mid N} (1 - 2/p)$.
* `DirichletCharacter.IsPrimitive.jacobiSum_one_right`,
  `DirichletCharacter.IsPrimitive.jacobiSum_one_left`: $J(\chi, 1) = J(1, \chi) = \mu(N)$.
* `DirichletCharacter.IsPrimitive.jacobiSum_inv`: $J(\chi, \chi^{-1}) = \chi(-1) \mu(N)$.

## References

* K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, expository note,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf>, §3:
  Theorem 3.15 (p. 8), Corollary 3.16 (p. 9) and Theorem 3.17 (pp. 9–10).
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace DirichletCharacter

variable {R : Type*} [CommRing R] {N : ℕ} [NeZero N]

/-! ### Units congruent to `1` modulo a proper divisor -/

/-- A primitive character modulo `N` is nontrivial on the units congruent to `1` modulo any
proper divisor `d` of `N`. -/
private lemma exists_unit_castHom_eq_one_apply_ne_one {χ : DirichletCharacter R N}
    (hχ : χ.IsPrimitive) {d : ℕ} (hd : d ∣ N) (hdN : d ≠ N) :
    ∃ u : (ZMod N)ˣ, ZMod.castHom hd (ZMod d) u = 1 ∧ χ u ≠ 1 := by
  have hnot : ¬ χ.FactorsThrough d := by
    intro h
    have h1 : χ.conductor ≤ d := Nat.sInf_le h
    rw [hχ] at h1
    exact hdN (le_antisymm (Nat.le_of_dvd (NeZero.pos N) hd) h1)
  rw [factorsThrough_iff_ker_unitsMap hd, IsConcreteLE.le_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu, hu'⟩ := hnot
  refine ⟨u, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, ZMod.unitsMap_def, ← Units.val_inj, Units.coe_map] at hu
    simpa using hu
  · rw [MonoidHom.mem_ker, ← Units.val_inj] at hu'
    simpa using hu'

/-- The sum of a primitive character modulo `N` over the residues congruent to `1` modulo a
proper divisor of `N` vanishes. -/
private lemma sum_castHom_eq_one_eq_zero [IsDomain R] {χ : DirichletCharacter R N}
    (hχ : χ.IsPrimitive) {d : ℕ} (hd : d ∣ N) (hdN : d ≠ N) :
    ∑ a : ZMod N with ZMod.castHom hd (ZMod d) a = 1, χ a = 0 := by
  obtain ⟨u, hu, hχu⟩ := exists_unit_castHom_eq_one_apply_ne_one hχ hd hdN
  set S := ∑ a : ZMod N with ZMod.castHom hd (ZMod d) a = 1, χ a with hS
  have h : S = χ u * S := by
    rw [hS, sum_filter, mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (Units.mulLeft u)]
    refine sum_congr rfl fun a _ => ?_
    simp only [Units.mulLeft_apply, map_mul, hu, one_mul, mul_ite, mul_zero]
  have h0 : (1 - χ u) * S = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd (sub_eq_zero.1 h1).symm hχu
  · exact h1

/-- Membership in the residues congruent to `1` modulo a divisor `d`, in terms of the
representative of `1 - a`. -/
private lemma dvd_val_one_sub_iff {d : ℕ} (hd : d ∣ N) (a : ZMod N) :
    d ∣ (1 - a).val ↔ ZMod.castHom hd (ZMod d) a = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hd), map_sub,
    map_one, sub_eq_zero, eq_comm]

/-! ### The Gauss–Jacobi relation -/

/-- Scaling the shift of a convolution of two characters by a unit. -/
private lemma sum_mul_apply_unit_mul_sub (χ₁ χ₂ : DirichletCharacter R N) (u : (ZMod N)ˣ)
    (c : ZMod N) :
    ∑ a, χ₁ a * χ₂ (u * c - a) = (χ₁ * χ₂) u * ∑ a, χ₁ a * χ₂ (c - a) := by
  rw [← Equiv.sum_comp (Units.mulLeft u), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Units.mulLeft_apply, ← mul_sub, map_mul, MulChar.mul_apply]
  ring

/-- The convolution of two characters with primitive product vanishes at a nonunit. -/
private lemma sum_mul_apply_sub_eq_zero [IsDomain R] {χ₁ χ₂ : DirichletCharacter R N}
    (h : (χ₁ * χ₂).IsPrimitive) {c : ZMod N} (hc : ¬ IsUnit c) :
    ∑ a, χ₁ a * χ₂ (c - a) = 0 := by
  set g := c.val.gcd N with hg
  have hgN : g ∣ N := Nat.gcd_dvd_right _ _
  have hd : N / g ∣ N := Nat.div_dvd_of_dvd hgN
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hg1 : g ≠ 1 := by
    intro h1
    apply hc
    rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.isUnit_iff_coprime _ _).2 h1
  have hdN : N / g ≠ N := (Nat.div_lt_self (NeZero.pos N) (by omega)).ne
  obtain ⟨u, hu, hχu⟩ := exists_unit_castHom_eq_one_apply_ne_one h hd hdN
  have hcu : (u : ZMod N) * c = c := by
    have h1 : N / g ∣ ((u : ZMod N) - 1).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hd),
        map_sub, map_one, hu, sub_self]
    have h2 : N ∣ c.val * ((u : ZMod N) - 1).val := by
      exact (dvd_of_eq (Nat.mul_div_cancel' hgN).symm).trans
        (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) h1)
    have h3 : c * ((u : ZMod N) - 1) = 0 := by
      have : c * ((u : ZMod N) - 1) = ((c.val * ((u : ZMod N) - 1).val : ℕ) : ZMod N) := by
        simp
      rw [this, ZMod.natCast_eq_zero_iff]
      exact h2
    linear_combination h3
  set S := ∑ a, χ₁ a * χ₂ (c - a) with hS
  have key := sum_mul_apply_unit_mul_sub χ₁ χ₂ u c
  rw [hcu, ← hS] at key
  have h0 : (1 - (χ₁ * χ₂) u) * S = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd (sub_eq_zero.1 h1).symm hχu
  · exact h1

/-- **Gauss sums and Jacobi sums of Dirichlet characters.** Let $\chi_1, \chi_2$ be Dirichlet
characters modulo $N \ge 1$ with values in an integral domain $R$ such that $\chi_1 \chi_2$ is
primitive, and let $\psi$ be an additive character of $\mathbb{Z}/N\mathbb{Z}$ with values in $R$.
Then $G(\chi_1, \psi) G(\chi_2, \psi) = J(\chi_1, \chi_2) G(\chi_1 \chi_2, \psi)$, where
$G(\chi, \psi) = \sum_{a \bmod N} \chi(a) \psi(a)$ and
$J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$.

Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Theorem 3.15, states this for
complex-valued characters with $\psi(a) = e^{2\pi i a/N}$. -/
theorem gaussSum_mul_gaussSum_eq_jacobiSum_mul_gaussSum [IsDomain R]
    {χ₁ χ₂ : DirichletCharacter R N} (h : (χ₁ * χ₂).IsPrimitive) (ψ : AddChar (ZMod N) R) :
    gaussSum χ₁ ψ * gaussSum χ₂ ψ = jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ := by
  have hc : ∀ c : ZMod N, ∑ a, χ₁ a * χ₂ (c - a) = (χ₁ * χ₂) c * jacobiSum χ₁ χ₂ := by
    intro c
    by_cases hc : IsUnit c
    · obtain ⟨v, rfl⟩ := hc
      have := sum_mul_apply_unit_mul_sub χ₁ χ₂ v 1
      rwa [mul_one] at this
    · rw [sum_mul_apply_sub_eq_zero h hc, MulChar.map_nonunit _ hc, zero_mul]
  rw [gaussSum_mul, gaussSum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul, hc c]
  ring

/-- **Absolute value of Jacobi sums of primitive Dirichlet characters.** If $\chi_1$, $\chi_2$
and $\chi_1 \chi_2$ are primitive complex Dirichlet characters modulo $N \ge 1$, then
$|J(\chi_1, \chi_2)| = \sqrt{N}$, where
$J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$.

Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Corollary 3.16. -/
theorem norm_jacobiSum {χ₁ χ₂ : DirichletCharacter ℂ N} (h₁ : χ₁.IsPrimitive)
    (h₂ : χ₂.IsPrimitive) (h : (χ₁ * χ₂).IsPrimitive) :
    ‖jacobiSum χ₁ χ₂‖ = √(N : ℝ) := by
  have key := congrArg norm (gaussSum_mul_gaussSum_eq_jacobiSum_mul_gaussSum h ZMod.stdAddChar)
  rw [norm_mul, norm_mul, norm_gaussSum_stdAddChar h₁, norm_gaussSum_stdAddChar h₂,
    norm_gaussSum_stdAddChar h] at key
  have hpos : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  exact (mul_right_cancel₀ hpos.ne' key).symm

/-! ### Values at trivial and inverse characters -/

/-- The trivial character at `1 - a` as a Möbius sum over the divisors of `N` dividing the
representative of `1 - a`. -/
private lemma one_apply_one_sub_eq_sum_moebius (a : ZMod N) :
    (1 : DirichletCharacter R N) (1 - a) = ∑ d ∈ N.divisors with d ∣ (1 - a).val, (μ d : R) := by
  set k := (1 - a).val
  have hfilter : {d ∈ N.divisors | d ∣ k} = (k.gcd N).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff, NeZero.ne N, and_false, not_false_eq_true, and_true]
    tauto
  have hsum : ∑ d ∈ (k.gcd N).divisors, (μ d : ℤ) = if k.gcd N = 1 then 1 else 0 := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f (k.gcd N)) moebius_mul_coe_zeta
    simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] using this
  have hunit : IsUnit (1 - a) ↔ k.gcd N = 1 := by
    rw [← ZMod.natCast_zmod_val (1 - a), ZMod.isUnit_iff_coprime]
  rw [hfilter, ← Int.cast_sum, hsum]
  by_cases h : IsUnit (1 - a)
  · rw [MulChar.one_apply h]
    simp [hunit.1 h]
  · rw [MulChar.map_nonunit _ h]
    simp [mt hunit.2 h]

/-- `J(χ, 1)` as a Möbius sum over the divisors of `N`. -/
private lemma jacobiSum_one_eq_sum (χ : DirichletCharacter R N) :
    jacobiSum χ 1 = ∑ d ∈ N.divisors, (μ d : R) * ∑ a : ZMod N with d ∣ (1 - a).val, χ a := by
  rw [jacobiSum]
  simp_rw [one_apply_one_sub_eq_sum_moebius, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- The only residue `a` modulo `N` with `N ∣ (1 - a).val` is `1`. -/
private lemma sum_dvd_val_one_sub_self (χ : DirichletCharacter R N) :
    ∑ a : ZMod N with N ∣ (1 - a).val, χ a = 1 := by
  have h : ∀ a : ZMod N, N ∣ (1 - a).val ↔ a = 1 := by
    intro a
    constructor
    · intro h
      have h0 : (1 - a).val = 0 := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
      rw [ZMod.val_eq_zero, sub_eq_zero] at h0
      exact h0.symm
    · rintro rfl
      simp
  simp only [h, filter_eq', mem_univ, ite_true, sum_singleton, map_one]

/-- **Jacobi sum of a primitive Dirichlet character and the trivial character.** If $\chi$ is a
primitive Dirichlet character modulo $N \ge 1$ with values in an integral domain, then
$J(\chi, 1_N) = \mu(N)$, where $1_N$ is the trivial character modulo $N$,
$J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$ and $\mu$ is the Möbius
function.

Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Theorem 3.17(2), states this for
complex-valued characters. -/
theorem IsPrimitive.jacobiSum_one_right [IsDomain R] {χ : DirichletCharacter R N}
    (hχ : χ.IsPrimitive) : jacobiSum χ 1 = μ N := by
  rw [jacobiSum_one_eq_sum, sum_eq_single N]
  · rw [sum_dvd_val_one_sub_self, mul_one]
  · intro d hd hdN
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    rw [filter_congr (fun a _ => dvd_val_one_sub_iff hdvd a),
      sum_castHom_eq_one_eq_zero hχ hdvd hdN, mul_zero]
  · intro h
    exact absurd (Nat.mem_divisors_self N (NeZero.ne N)) h

/-- **Jacobi sum of the trivial character and a primitive Dirichlet character.** If $\chi$ is a
primitive Dirichlet character modulo $N \ge 1$ with values in an integral domain, then
$J(1_N, \chi) = \mu(N)$, where $1_N$ is the trivial character modulo $N$,
$J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$ and $\mu$ is the Möbius
function.

Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Theorem 3.17(2), states this for
complex-valued characters. -/
theorem IsPrimitive.jacobiSum_one_left [IsDomain R] {χ : DirichletCharacter R N}
    (hχ : χ.IsPrimitive) : jacobiSum 1 χ = μ N := by
  rw [jacobiSum_comm, hχ.jacobiSum_one_right]

/-- `J(χ, χ⁻¹) = χ(-1) J(χ, 1)` for every Dirichlet character, through the substitution
`a ↦ a / (1 - a)`. -/
private lemma jacobiSum_inv_eq (χ : DirichletCharacter R N) :
    jacobiSum χ χ⁻¹ = χ (-1) * jacobiSum χ 1 := by
  have hL : jacobiSum χ χ⁻¹ =
      ∑ a : ZMod N with IsUnit (1 - a), χ (a * Ring.inverse (1 - a)) := by
    rw [jacobiSum, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [MulChar.inv_apply, map_mul]
    · rw [MulChar.map_nonunit _ h, mul_zero]
  have hR : χ (-1) * jacobiSum χ 1 = ∑ b : ZMod N with IsUnit (1 + b), χ b := by
    rw [jacobiSum, mul_sum, sum_filter]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    refine sum_congr rfl fun b _ => ?_
    simp only [Equiv.neg_apply, sub_neg_eq_add]
    split_ifs with h
    · rw [MulChar.one_apply h, mul_one, ← map_mul, neg_one_mul, neg_neg]
    · rw [MulChar.map_nonunit _ h, mul_zero, mul_zero]
  rw [hL, hR]
  refine sum_nbij' (fun a => a * Ring.inverse (1 - a)) (fun b => b * Ring.inverse (1 + b))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    obtain ⟨v, hv⟩ := ha
    rw [← hv, Ring.inverse_unit]
    have e1 : (v : ZMod N) * ↑v⁻¹ = 1 := v.mul_inv
    have : 1 + a * ↑v⁻¹ = ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      linear_combination -e1 + ((v⁻¹ : (ZMod N)ˣ) : ZMod N) * hv
    rw [this]
    exact v⁻¹.isUnit
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    obtain ⟨w, hw⟩ := hb
    rw [← hw, Ring.inverse_unit]
    have e1 : (w : ZMod N) * ↑w⁻¹ = 1 := w.mul_inv
    have : 1 - b * ↑w⁻¹ = ((w⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      linear_combination -e1 + ((w⁻¹ : (ZMod N)ˣ) : ZMod N) * hw
    rw [this]
    exact w⁻¹.isUnit
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨v, hv⟩ := ha
    simp only [← hv, Ring.inverse_unit]
    have e1 : (v : ZMod N) * ↑v⁻¹ = 1 := v.mul_inv
    have : 1 + a * ↑v⁻¹ = ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      linear_combination -e1 + ((v⁻¹ : (ZMod N)ˣ) : ZMod N) * hv
    rw [this, Ring.inverse_unit, inv_inv, Units.inv_mul_cancel_right]
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨w, hw⟩ := hb
    simp only [← hw, Ring.inverse_unit]
    have e1 : (w : ZMod N) * ↑w⁻¹ = 1 := w.mul_inv
    have : 1 - b * ↑w⁻¹ = ((w⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      linear_combination -e1 + ((w⁻¹ : (ZMod N)ˣ) : ZMod N) * hw
    rw [this, Ring.inverse_unit, inv_inv, Units.inv_mul_cancel_right]

/-- **Jacobi sum of a primitive Dirichlet character and its inverse.** If $\chi$ is a primitive
Dirichlet character modulo $N \ge 1$ with values in an integral domain, then
$J(\chi, \chi^{-1}) = \chi(-1) \mu(N)$, where
$J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$ and $\mu$ is the Möbius
function.

Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Theorem 3.17(3), states this for
complex-valued characters, where $\chi^{-1} = \overline{\chi}$. -/
theorem IsPrimitive.jacobiSum_inv [IsDomain R] {χ : DirichletCharacter R N}
    (hχ : χ.IsPrimitive) : jacobiSum χ χ⁻¹ = χ (-1) * μ N := by
  rw [jacobiSum_inv_eq, hχ.jacobiSum_one_right]

/-- The number of units congruent to `1` modulo a divisor `d` of `N`, times `φ d`, is `φ N`. -/
private lemma card_units_dvd_val_one_sub_mul_totient {d : ℕ} (hd : d ∣ N) :
    #{u : (ZMod N)ˣ | d ∣ (1 - (u : ZMod N)).val} * d.totient = N.totient := by
  have : NeZero d := ⟨fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  set K := (ZMod.unitsMap hd).ker
  have hK : #{u : (ZMod N)ˣ | d ∣ (1 - (u : ZMod N)).val} = Nat.card K := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun u => ?_)
    rw [dvd_val_one_sub_iff hd, MonoidHom.mem_ker, ZMod.unitsMap_def, ← Units.val_inj,
      Units.coe_map]
    simp
  have hrange : Nat.card (ZMod.unitsMap hd).range = d.totient := by
    rw [MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective hd), Subgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hK, ← hrange, ← Subgroup.index_ker, Subgroup.card_mul_index, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- The reciprocal of Euler's totient function, as a multiplicative arithmetic function. -/
private noncomputable def invTotient (K : Type*) [Field K] : ArithmeticFunction K :=
  ⟨fun d => ((d.totient : K))⁻¹, by simp⟩

private lemma invTotient_isMultiplicative (K : Type*) [Field K] :
    (invTotient K).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invTotient], fun {m n} _ _ hmn => ?_⟩
  simp only [invTotient, coe_mk, Nat.totient_mul hmn, Nat.cast_mul, mul_inv]

/-- **Jacobi sum of the trivial Dirichlet character with itself.** For every $N \ge 1$ and every
field $K$ of characteristic zero, the trivial character $1_N$ modulo $N$ with values in $K$
satisfies $J(1_N, 1_N) = N \prod_{p \mid N} (1 - 2/p)$, where $p$ runs over the prime factors of
$N$ and $J(\chi_1, \chi_2) = \sum_{a \bmod N} \chi_1(a) \chi_2(1 - a)$.

Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Theorem 3.17(1), states this for
complex-valued characters. -/
theorem jacobiSum_one_one (K : Type*) [Field K] [CharZero K] :
    jacobiSum (1 : DirichletCharacter K N) 1 = N * ∏ p ∈ N.primeFactors, (1 - 2 / (p : K)) := by
  have hinner : ∀ d ∈ N.divisors,
      ∑ a : ZMod N with d ∣ (1 - a).val, (1 : DirichletCharacter K N) a =
        N.totient * invTotient K d := by
    intro d hd
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hd0 : (d.totient : K) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_dvd_of_pos hdvd (NeZero.pos N))).ne'
    have hsum : ∑ a : ZMod N with d ∣ (1 - a).val, (1 : DirichletCharacter K N) a =
        #{u : (ZMod N)ˣ | d ∣ (1 - (u : ZMod N)).val} := by
      rw [sum_filter, card_filter, Nat.cast_sum]
      rw [← sum_subset (subset_univ (univ.map ⟨Units.val, Units.val_injective⟩)), sum_map]
      · refine sum_congr rfl fun u _ => ?_
        simp only [Function.Embedding.coeFn_mk, MulChar.one_apply_coe]
        split_ifs <;> simp
      · intro a _ ha
        have hnu : ¬ IsUnit a := by
          rintro ⟨u, rfl⟩
          exact ha (mem_map_of_mem _ (mem_univ u))
        simp [MulChar.map_nonunit _ hnu]
    rw [hsum, invTotient, coe_mk, eq_mul_inv_iff_mul_eq₀ hd0]
    exact_mod_cast card_units_dvd_val_one_sub_mul_totient hdvd
  rw [jacobiSum_one_eq_sum, sum_congr rfl fun d hd => by rw [hinner d hd]]
  simp_rw [mul_left_comm _ (N.totient : K)]
  rw [← mul_sum, ← (invTotient_isMultiplicative K).prodPrimeFactors_one_sub _ (NeZero.ne N)]
  have htot : (N.totient : K) = N * ∏ p ∈ N.primeFactors, (1 - (p : K)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → K) (Nat.totient_eq_mul_prod_factors N)
    push_cast at this
    exact this
  rw [htot, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp'.ne_zero
  have hp1 : (p : K) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp'.one_lt.ne')
  simp only [invTotient, coe_mk, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  field_simp
  ring

end DirichletCharacter
