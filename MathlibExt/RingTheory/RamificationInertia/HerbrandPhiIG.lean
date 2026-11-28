/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.HerbrandPhi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The Herbrand function `φ` through `i_G`, and its inverse `ψ`

Let a finite group `G` act on a commutative ring `B` by ring automorphisms, let `P` be an ideal of
`B`, let `G_i = Ideal.ramificationGroup G P i` be the lower ramification groups, `g_i = |G_i|`, and
let `φ = Ideal.herbrandFunction G P` be the Herbrand function. This file proves:

* `IsDiscreteValuationRing.herbrandFunction_eq_sum_min_iG`: for a discrete valuation ring `B`,
  `P` its maximal ideal, `G` fixing the image of a commutative ring `A`, and `x` a generator of `B`
  as an `A`-algebra, `φ(u) = (1 / g_0) ∑_{s ∈ G} min {i_G(s), u + 1} - 1` for every real `u ≥ -1`
  (Fontaine–Ouyang, Proposition 1.70), the minimum being taken in `ℝ≥0∞` (so that
  `min {∞, u + 1} = u + 1`) and read back in `ℝ`;
* `Ideal.herbrandFunction_add_one_eq`: `φ(u) + 1 = (g_0 + ⋯ + g_{m-1} + (u + 1 - m) g_m) / g_0` for
  a natural number `m` and `m - 1 ≤ u ≤ m`, the form of (1.40) used for the proof;
* `Ideal.herbrandOrderIso`: `φ` is an order isomorphism of `ℝ` onto itself, and
  `Ideal.herbrandHomeomorph` is the homeomorphism of `[-1, +∞)` onto itself that it restricts to;
* `Ideal.herbrandPsi`: the inverse `ψ` of `φ`, with `Ideal.continuous_herbrandPsi`,
  `Ideal.strictMono_herbrandPsi`, `Ideal.herbrandFunction_herbrandPsi`,
  `Ideal.herbrandPsi_herbrandFunction`, `Ideal.herbrandPsi_of_le_zero` and
  `Ideal.symm_herbrandHomeomorph_apply`;
* `Ideal.eqOn_herbrandFunction_of_hasDerivWithinAt`: a function continuous on `[-1, +∞)` with
  value `-1` at `-1` and the right derivative of `φ` at every `u ≥ -1` agrees with `φ` on
  `[-1, +∞)`.

## Scope

The general setting is a finite group acting on a commutative ring with an ideal; for the formula
through `i_G` it is a discrete valuation ring with a generator over a ring fixed by the group. The
page's setting (a finite Galois extension of complete discretely valued fields with perfect
residue fields of characteristic `p`, `G = Gal(L / K)` acting on `𝒪_L`) is one instance; the
existence of the generator is a hypothesis here. The uniqueness statement uses only continuity,
the value at `-1` and the right derivative; the page's further conditions (piecewise linearity,
`φ(0) = 0`, the left derivative) are not needed for it.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.3.3,
  p. 27, Proposition 1.70 and its proof; pp. 26–27, Proposition 1.69 ("Moreover, `Φ` is
  characterized by these properties"); p. 27, after Theorem 1.71 ("Since the function `Φ` is a
  homeomorphism of `[−1, +∞)` onto itself, its inverse exists").
-/

@[expose] public section

open scoped ENNReal

namespace Ideal

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)
  [Finite G]

/-- **The Herbrand function on `[m - 1, m]`.** For a finite group `G`, a natural number `m` and
`m - 1 ≤ u ≤ m`, `φ(u) + 1 = (g_0 + ⋯ + g_{m-1} + (u + 1 - m) g_m) / g_0`, where
`g_i = |ramificationGroup G P i|`. For `m = 0` this is `φ(u) = u` on `[-1, 0]`; for `m ≥ 1` it is
(1.40) of Fontaine–Ouyang on `[m - 1, m]`. -/
theorem herbrandFunction_add_one_eq (m : ℕ) {u : ℝ} (hm : (m : ℝ) - 1 ≤ u) (hu : u ≤ m) :
    herbrandFunction G P u + 1 =
      ((∑ j ∈ Finset.range m, (Nat.card (ramificationGroup G P j) : ℝ)) +
        (u + 1 - m) * Nat.card (ramificationGroup G P m)) /
        Nat.card (ramificationGroup G P 0) := by
  have h0 : (Nat.card (ramificationGroup G P 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rcases m with _ | k
  · simp only [Nat.cast_zero] at hu
    rw [herbrandFunction_of_le_zero G P hu, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [Nat.cast_zero, sub_zero]
    rw [mul_div_assoc, div_self h0, mul_one]
  · have hk : (k : ℝ) ≤ u := by push_cast at hm; linarith
    have hk' : u ≤ k + 1 := by push_cast at hu; linarith
    rw [herbrandFunction_eq G P k hk hk', Finset.sum_range_succ']
    field_simp
    push_cast
    ring

/-- For a finite group `G`, the Herbrand function is a surjection of `ℝ` onto `ℝ`: it maps
`[-1, +∞)` onto itself and is the identity on `(-∞, 0]`. -/
theorem surjective_herbrandFunction : Function.Surjective (herbrandFunction G P) := by
  intro v
  rcases le_or_gt (-1) v with h | h
  · have hv : v ∈ herbrandFunction G P '' Set.Ici (-1) := by
      rw [image_herbrandFunction_Ici]
      exact h
    obtain ⟨u, -, hu⟩ := hv
    exact ⟨u, hu⟩
  · exact ⟨v, herbrandFunction_of_le_zero G P (by linarith)⟩

/-- **`φ` as an order isomorphism.** For a finite group `G`, the Herbrand function, which is
strictly increasing and onto, as an order isomorphism of `ℝ` onto itself. -/
noncomputable def herbrandOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (herbrandFunction G P) (strictMono_herbrandFunction G P)
    (surjective_herbrandFunction G P)

/-- The order isomorphism `herbrandOrderIso G P` is the Herbrand function. -/
@[simp]
theorem coe_herbrandOrderIso : ⇑(herbrandOrderIso G P) = herbrandFunction G P :=
  rfl

/-- **The inverse Herbrand function `ψ`.** For a finite group `G`, `herbrandPsi G P` is the inverse
of the Herbrand function `φ = herbrandFunction G P`, as a function `ℝ → ℝ`; on `[-1, +∞)` it is the
function `ψ` of Fontaine–Ouyang, p. 27. -/
noncomputable def herbrandPsi (v : ℝ) : ℝ :=
  (herbrandOrderIso G P).symm v

/-- `φ(ψ(v)) = v` for every real `v`. -/
@[simp]
theorem herbrandFunction_herbrandPsi (v : ℝ) : herbrandFunction G P (herbrandPsi G P v) = v :=
  (herbrandOrderIso G P).apply_symm_apply v

/-- `ψ(φ(u)) = u` for every real `u`. -/
@[simp]
theorem herbrandPsi_herbrandFunction (u : ℝ) : herbrandPsi G P (herbrandFunction G P u) = u :=
  (herbrandOrderIso G P).symm_apply_apply u

/-- For a finite group `G`, `ψ` is strictly increasing on `ℝ`. -/
theorem strictMono_herbrandPsi : StrictMono (herbrandPsi G P) :=
  (herbrandOrderIso G P).symm.strictMono

/-- **`ψ` is continuous.** For a finite group `G`, the inverse `ψ` of the Herbrand function is
continuous on `ℝ`. -/
theorem continuous_herbrandPsi : Continuous (herbrandPsi G P) :=
  (herbrandOrderIso G P).symm.toHomeomorph.continuous

/-- `ψ(v) = v` for every `v ≤ 0`. -/
theorem herbrandPsi_of_le_zero {v : ℝ} (hv : v ≤ 0) : herbrandPsi G P v = v := by
  conv_lhs => rw [← herbrandFunction_of_le_zero G P hv]
  exact herbrandPsi_herbrandFunction G P v

/-- **`φ` is a homeomorphism of `[-1, +∞)` onto itself** (Fontaine–Ouyang, §1.3.3, p. 27, after
Theorem 1.71). For a finite group `G`, the restriction of the Herbrand function to `[-1, +∞)`, as a
homeomorphism of `[-1, +∞)` onto itself; its inverse is the restriction of `ψ`
(`symm_herbrandHomeomorph_apply`). -/
noncomputable def herbrandHomeomorph : Set.Ici (-1 : ℝ) ≃ₜ Set.Ici (-1 : ℝ) :=
  (herbrandOrderIso G P).toHomeomorph.subtype fun u => by
    simp only [Set.mem_Ici, OrderIso.coe_toHomeomorph]
    rw [← (herbrandOrderIso G P).le_iff_le, coe_herbrandOrderIso, herbrandFunction_neg_one]

/-- The homeomorphism `herbrandHomeomorph G P` of `[-1, +∞)` is the Herbrand function. -/
theorem herbrandHomeomorph_apply (u : Set.Ici (-1 : ℝ)) :
    (herbrandHomeomorph G P u : ℝ) = herbrandFunction G P u :=
  rfl

/-- The inverse of the homeomorphism `herbrandHomeomorph G P` of `[-1, +∞)` is `ψ`. -/
theorem symm_herbrandHomeomorph_apply (v : Set.Ici (-1 : ℝ)) :
    ((herbrandHomeomorph G P).symm v : ℝ) = herbrandPsi G P v :=
  rfl

/-- **`φ` is characterized by its right derivative** (Fontaine–Ouyang, Proposition 1.69,
"Moreover, `Φ` is characterized by these properties"). For a finite group `G`, let `f : ℝ → ℝ` be
continuous on `[-1, +∞)`, with `f(-1) = -1`, and with right derivative `1 / (G_0 : G_{⌊u⌋+1})`
(the right derivative of `φ`, `hasDerivWithinAt_herbrandFunction_Ici`) at every `u ≥ -1`. Then `f`
agrees with the Herbrand function on `[-1, +∞)`. -/
theorem eqOn_herbrandFunction_of_hasDerivWithinAt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici (-1))) (hf1 : f (-1) = -1)
    (hf' : ∀ u : ℝ, -1 ≤ u → HasDerivWithinAt f
      ((ramificationGroup G P (⌊u⌋ + 1)).relIndex (ramificationGroup G P 0) : ℝ)⁻¹ (Set.Ici u) u) :
    Set.EqOn f (herbrandFunction G P) (Set.Ici (-1)) := by
  intro b hb
  exact eq_of_has_deriv_right_eq (a := -1) (b := b)
    (f' := fun u => ((ramificationGroup G P (⌊u⌋ + 1)).relIndex (ramificationGroup G P 0) : ℝ)⁻¹)
    (fun u hu => hf' u hu.1) (fun u _ => hasDerivWithinAt_herbrandFunction_Ici G P u)
    (hf.mono Set.Icc_subset_Ici_self) (continuous_herbrandFunction G P).continuousOn
    (by rw [hf1, herbrandFunction_neg_one]) b ⟨hb, le_rfl⟩

end Ideal

namespace IsDiscreteValuationRing

open IsLocalRing

/-- For `i : ℕ∞`, a natural number `m` and `m - 1 ≤ u ≤ m`, the truncation `min {i, u + 1}` is
`#{j < m | j + 1 ≤ i} + (u + 1 - m) [m + 1 ≤ i]`. -/
private theorem toReal_min_eq (i : ℕ∞) (m : ℕ) {u : ℝ} (hm : (m : ℝ) - 1 ≤ u) (hu : u ≤ m) :
    (min (i : ℝ≥0∞) (ENNReal.ofReal (u + 1))).toReal =
      (∑ j ∈ Finset.range m, if ((j + 1 : ℕ) : ℕ∞) ≤ i then (1 : ℝ) else 0) +
        (u + 1 - m) * if ((m + 1 : ℕ) : ℕ∞) ≤ i then (1 : ℝ) else 0 := by
  have hu1 : 0 ≤ u + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  induction i using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, le_top, min_eq_right, ENNReal.toReal_ofReal hu1, ↓reduceIte,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  | coe n =>
    rw [ENat.toENNReal_coe, ENNReal.toReal_min (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hu1]
    simp only [Nat.cast_le]
    rw [Finset.sum_boole]
    rcases le_or_gt (m + 1) n with h | h
    · have hf : {j ∈ Finset.range m | j + 1 ≤ n} = Finset.range m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have hn : u + 1 ≤ n := by
        have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
        push_cast at this
        linarith
      rw [hf, Finset.card_range, min_eq_right hn]
      simp only [h, ↓reduceIte]
      ring
    · have hf : {j ∈ Finset.range m | j + 1 ≤ n} = Finset.range n := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have hn : (n : ℝ) ≤ u + 1 := by
        have : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
        linarith
      rw [hf, Finset.card_range, min_eq_left hn]
      simp only [show ¬m + 1 ≤ n by omega, ↓reduceIte]
      ring

/-- **The Herbrand function through `i_G`** (Fontaine–Ouyang, Proposition 1.70). Let a finite group
`G` act on the discrete valuation ring `B` by ring automorphisms fixing the image of a commutative
ring `A`, let `x` generate `B` as an `A`-algebra, and let `g_0 = |G_0|` with
`G_0 = ramificationGroup G 𝔪_B 0`. For every real `u ≥ -1`,
`φ(u) = (1 / g_0) ∑_{s ∈ G} min {i_G(s), u + 1} - 1`, where `φ = herbrandFunction G 𝔪_B` and the
minimum is taken in `ℝ≥0∞` (so `min {∞, u + 1} = u + 1`) and converted to a real number. -/
theorem herbrandFunction_eq_sum_min_iG {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] {G : Type*} [Group G] [Fintype G] [MulSemiringAction G B]
    {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B] {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) {u : ℝ} (hu : -1 ≤ u) :
    Ideal.herbrandFunction G (maximalIdeal B) u =
      1 / (Nat.card (Ideal.ramificationGroup G (maximalIdeal B) 0) : ℝ) *
        ∑ s : G, (min (iG x s : ℝ≥0∞) (ENNReal.ofReal (u + 1))).toReal - 1 := by
  classical
  set m := ⌈u⌉₊ with hm_def
  have hm : (m : ℝ) - 1 ≤ u := by
    rcases le_or_gt u 0 with h | h
    · rw [hm_def, Nat.ceil_eq_zero.mpr h, Nat.cast_zero]
      linarith
    · linarith [Nat.ceil_lt_add_one h.le]
  have hu' : u ≤ m := Nat.le_ceil u
  have hcard : ∀ j : ℕ, (∑ s : G, if ((j + 1 : ℕ) : ℕ∞) ≤ iG x s then (1 : ℝ) else 0) =
      Nat.card (Ideal.ramificationGroup G (maximalIdeal B) j) := by
    intro j
    have e : ∀ s : G, ((j + 1 : ℕ) : ℕ∞) ≤ iG x s ↔
        s ∈ Ideal.ramificationGroup G (maximalIdeal B) j := by
      intro s
      rw [← le_iG_iff_mem_ramificationGroup hx, Int.toNat_natCast_add_one]
    simp_rw [e]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : ∑ s : G, (min (iG x s : ℝ≥0∞) (ENNReal.ofReal (u + 1))).toReal =
      (∑ j ∈ Finset.range m, (Nat.card (Ideal.ramificationGroup G (maximalIdeal B) j) : ℝ)) +
        (u + 1 - m) * Nat.card (Ideal.ramificationGroup G (maximalIdeal B) m) := by
    rw [Finset.sum_congr rfl fun s _ => toReal_min_eq (iG x s) m hm hu', Finset.sum_add_distrib,
      Finset.sum_comm, ← Finset.mul_sum, hcard m]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hcard j
  have h := Ideal.herbrandFunction_add_one_eq G (maximalIdeal B) m hm hu'
  rw [hsum, one_div_mul_eq_div, ← h]
  ring

end IsDiscreteValuationRing
