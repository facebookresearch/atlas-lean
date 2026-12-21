/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Coefficients
public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Polynomial
import Mathlib.Tactic

/-!
# Positive homogeneous generators of a marked polynomial lattice
-/

public noncomputable section
open AddSubgroup Polynomial
namespace PolynomialLattice

@[expose]
def reciprocal (d : ℕ → ℕ) (n : ℕ) : ℚ := (d n : ℚ)⁻¹

private lemma frac_mem (u a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (u : ℚ) / a ∈ zmultiples (b : ℚ)⁻¹ ↔ a ∣ u * b := by
  rw [mem_zmultiples_iff, ← Int.natCast_dvd_natCast]; push_cast
  constructor
  · rintro ⟨z,h⟩; refine ⟨z, ?_⟩; rw [zsmul_eq_mul] at h
    have : (z : ℚ) * a = (u : ℚ) * b := by
      field_simp [show (a : ℚ) ≠ 0 by positivity, show (b : ℚ) ≠ 0 by positivity] at h; linarith
    exact_mod_cast (this.symm.trans (mul_comm ..))
  · rintro ⟨z,h⟩; refine ⟨z, ?_⟩
    have h' : (u : ℚ) * b = (a : ℚ) * z := by exact_mod_cast h
    rw [zsmul_eq_mul]; field_simp; linarith

lemma reciprocal_closed {d : ℕ → ℕ} (hp : ∀ n, 0 < d n) (h0 : d 0 = 1) (h1 : d 1 = 1) :
    Closed (reciprocal d) ↔ Admissible d := by
  rw [closed_iff]
  have m (i j : ℕ) : reciprocal d i * reciprocal d j ∈ zmultiples (reciprocal d (i + j)) ↔
      d i * d j ∣ d (i + j) := by
    simpa [reciprocal, mul_comm] using
      frac_mem 1 (d i * d j) (d (i + j)) (mul_pos (hp i) (hp j)) (hp _)
  have c (i j : ℕ) : ((i + j).choose i : ℚ) * reciprocal d (i + j) ∈
      zmultiples (reciprocal d i * reciprocal d j) ↔
      d (i + j) ∣ (i + j).choose i * (d i * d j) := by
    simpa [reciprocal, mul_comm, div_eq_mul_inv] using
      frac_mem ((i + j).choose i) (d (i + j)) (d i * d j) (hp _) (mul_pos (hp _) (hp _))
  exact ⟨fun h => ⟨hp, h0, h1, fun i j => (m ..).mp (h.1 ..), fun i j => (c ..).mp (h.2 ..)⟩,
    fun h => ⟨fun i j => (m ..).mpr (h.product ..), fun i j => (c ..).mpr (h.coproduct ..)⟩⟩

private lemma contains_one {r : ℕ → ℚ} (h0 : r 0 = 1) (h1 : r 1 = 1) (h : Closed r) :
    ∀ n, 1 ∈ zmultiples (r n) := by
  intro n; induction n with
  | zero => rw [h0]; exact mem_zmultiples 1
  | succ n ih =>
    obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp ih
    have hm := ((closed_iff r).mp h).1 n 1; rw [h1, mul_one] at hm
    exact hz ▸ (zmultiples _).zsmul_mem hm z

private lemma one_generator {a : ℚ} (ha : 0 < a) (h : 1 ∈ zmultiples a) :
    ∃ n : ℕ, 0 < n ∧ a = (n : ℚ)⁻¹ := by
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp h; rw [zsmul_eq_mul] at hz
  have hpos : 0 < (z : ℚ) := pos_of_mul_pos_left (hz.symm ▸ zero_lt_one) ha.le
  lift z to ℕ using (show 0 ≤ z by exact_mod_cast hpos.le)
  refine ⟨z, by exact_mod_cast hpos, ?_⟩
  push_cast at hz; exact (eq_inv_of_mul_eq_one_right hz)

lemma reciprocal_injective : Function.Injective reciprocal := by
  intro a b e; funext n; have h := congrFun e n; change (a n : ℚ)⁻¹ = (b n : ℚ)⁻¹ at h
  exact_mod_cast inv_injective h

-- Positive generators provide coordinates for the subgroup classification in Orders.
theorem classify (r : ℕ → ℚ) (hr : ∀ n, 0 < r n) (h0 : r 0 = 1) (h1 : r 1 = 1) :
    Closed r ↔ ∃! s, r = reciprocal (denominator s) := by
  constructor
  · intro h; choose d hd he using fun n => one_generator (hr n) (contains_one h0 h1 h n)
    have e : r = reciprocal d := funext he
    have u (n) (hn : r n = 1) : d n = 1 := by
      have hh := (he n).symm.trans hn; simpa using hh
    have H := (reciprocal_closed hd (u 0 h0) (u 1 h1)).mp (e ▸ h)
    refine ⟨selection d, e.trans (congrArg reciprocal (denom_select H).symm), ?_⟩
    intro t ht; have et := reciprocal_injective (ht.symm.trans e)
    simpa only [select_denom] using congrArg selection et
  · rintro ⟨s,rfl,_⟩; have h := admissible s
    exact (reciprocal_closed h.pos h.zero h.one).mpr h

end PolynomialLattice
