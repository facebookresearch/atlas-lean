/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.VectorBundle.MobiusLineSections
public import MathlibExt.Topology.VectorBundle.MobiusLineDouble
import Mathlib.Tactic

/-! # Circle powers and the Möbius line -/
noncomputable section
open Set Function Complex
namespace MobiusLine

public theorem power_root (m : ℤ) : (∃ s : C(Circle, Circle), ∀ z, s z ^ 2 = z ^ m) ↔ Even m := by
  constructor
  · rintro ⟨s, hs⟩
    let f (z : Circle) : ℂ := ↑(s (z ^ 2) / z ^ m)
    have hc : Continuous f := continuous_subtype_val.comp
      ((s.continuous.comp (continuous_id.pow 2)).div' (continuous_id.zpow m))
    have sqone (z : Circle) : f z ^ 2 = 1 := by
      change ((s (z ^ 2) / z ^ m : Circle) : ℂ) ^ 2 = _
      rw [← Circle.coe_pow, div_pow, hs, ← zpow_natCast (z ^ m), ← zpow_mul,
        ← zpow_natCast z, ← zpow_mul, mul_comm m]; simp
    have c : f (-1) = f 1 := isPreconnected_univ.constant_of_mapsTo
      ((Set.finite_singleton (-1 : ℂ)).insert 1).isDiscrete hc.continuousOn
      (fun z _ ↦ by
        simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp (sqone z))
      trivial trivial
    by_contra h
    have hneg : ((-1 : Circle) : ℂ) ^ m = -1 := by
      simpa only [Circle.coe_neg, Circle.coe_one] using
        (Int.not_even_iff_odd.mp h).neg_one_zpow (α := ℂ)
    have d : s 1 / (-1 : Circle) ^ m = s 1 := by
      apply Circle.ext
      simpa [f, neg_sq] using c
    have : (-1 : Circle) ^ m = 1 := by simpa only [div_eq_self] using d
    have eq := congrArg (fun w : Circle ↦ (w : ℂ)) this
    rw [Circle.coe_zpow, hneg, Circle.coe_one] at eq; norm_num at eq
  · rintro ⟨k, rfl⟩; exact ⟨⟨fun z ↦ z ^ k, continuous_id.zpow k⟩,
      fun z ↦ by change (z ^ k) ^ 2 = z ^ (k + k); rw [zpow_add, sq]⟩

public def power (m : ℤ) : C(Circle, Circle) := ⟨fun z ↦ z ^ m, continuous_id.zpow m⟩

public theorem power_apply (m : ℤ) (z : Circle) : power m z = z ^ m := by rfl

public theorem power_section (m : ℤ) :
    (∃ f : C(Circle, ℂ), ∀ z, f z ∈ line (z ^ m) ∧ f z ≠ 0) ↔ Even m :=
  (section_iff_root (power m)).trans (power_root m)

/-- **Parity classifies product charts for circle powers of the real fixed line.**
For the family parametrized by the integer power map of the circle, a homeomorphism
over the circle to the product with the real line exists exactly when the exponent is even.

Source: Derived here for the twisted-line example in J. Davis and P. Kirk, *Lecture Notes
in Algebraic Topology*, Graduate Studies in Mathematics 35 (2001), §2.2, p. 31
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). -/
public theorem power_product (m : ℤ) :
    (∃ e : {p : Circle × ℂ // p.2 ∈ line (p.1 ^ m)} ≃ₜ Circle × ℝ,
      ∀ p, (e p).1 = p.val.1) ↔ Even m := (product_iff_root (power m)).trans (power_root m)

/-- **The Möbius line has no nonvanishing section, but its double is a product.**
For a unit complex number $z$ write $L_z=\{v\in\mathbb C : z\bar v=v\}$. There is no
continuous map $f$ from the circle to $\mathbb C$ with $f(z)\in L_z$ and $f(z)\ne0$ for every
$z$. The map $(z,v,w)\mapsto(z,v+iw)$ is a homeomorphism from the set of triples with
$v,w\in L_z$ (subspace topology of $S^1\times(\mathbb C\times\mathbb C)$) onto $S^1\times\mathbb C$.

Sources: Follows J. Davis and P. Kirk, *Lecture Notes in Algebraic Topology*, Graduate
Studies in Mathematics 35 (2001), §2.2, p. 31, the example preceding Exercise 23
([author PDF](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=48)). Also A. Hatcher,
*Vector Bundles and K-Theory*, version 2.2 (November 2017),
§1.1, pp. 8 and 10 (not read; unverified). -/
public theorem mobius_double :
    (¬ ∃ f : C(Circle, ℂ), ∀ z, f z ∈ line z ∧ f z ≠ 0) ∧
    (∃ e : {p : Circle × (ℂ × ℂ) // p.2.1 ∈ line p.1 ∧ p.2.2 ∈ line p.1} ≃ₜ Circle × ℂ,
      ∀ p, e p = (p.val.1, p.val.2.1 + I * p.val.2.2)) := by
  refine ⟨?_, doubleChart (.id Circle), doubleChart_apply (.id Circle)⟩
  simpa using (power_section 1).not.mpr (by decide)

end MobiusLine
end
