/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.RingTheory.DedekindHasse
import MathlibExt.RingTheory.UniversalSideDivisor

/-!
# A principal quadratic integer ring without a Euclidean function

## References

* Keith Conrad, [*Remarks about Euclidean domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), §5, Theorems 5.18 and 5.22, pp. 12–13.
-/

namespace QuadraticAlgebra

private abbrev R := QuadraticAlgebra ℤ (-5) 1
private abbrev K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

private instance : IsDomain R := Int.isDomain_iff.mpr (by
  rintro ⟨n, hn⟩; norm_num [discr_def] at hn; nlinarith [sq_nonneg n])

private instance : Fact (∀ t : ℚ, t^2 ≠ ((-5 : ℤ) : ℚ) + ((1 : ℤ) : ℚ)*t) :=
  ⟨fun t H ↦ by norm_num at H; nlinarith [sq_nonneg (2*t-1)]⟩

private lemma positive {z : R} (hz : z ≠ 0) : 0 < norm z := by
  rw [norm_def]; by_cases h : z.im = 0
  · have hr : z.re ≠ 0 := fun H ↦ hz (by ext <;> simp_all)
    simp [h, hr]
  · nlinarith [sq_nonneg (2*z.re+z.im), sq_pos_of_ne_zero h]

private lemma units {u : R} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hu)
  have hh : norm u = 1 := by have := positive hu.ne_zero; omega
  rw [norm_def] at hh
  have hi : u.im = 0 := by by_contra H; nlinarith [sq_nonneg (2*u.re+u.im), sq_pos_of_ne_zero H]
  simp only [hi, mul_zero, add_zero, sub_zero] at hh
  have hr : u.re = 1 ∨ u.re = -1 := by
    have H : (u.re-1)*(u.re+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp H with H | H <;> omega
  rcases hr with h | h
  · left; ext <;> simp [h, hi]
  · right; ext <;> simp [h, hi]

private lemma no_division : ¬ ∃ d : {z : R // z ≠ 0} → ℕ, ∀ (x b : R) (hb : b ≠ 0),
    ∃ q r : R, x = b*q+r ∧ ∀ hr : r ≠ 0, d ⟨r,hr⟩ < d ⟨b,hb⟩ := by
  have h2 : ¬ IsUnit (2 : R) := by
    intro H; rcases units H with h | h <;> have := congrArg re h <;> norm_num at this
  have hnf : ¬ IsField R := by
    intro H; apply h2; apply isUnit_iff_exists_inv.mpr
    exact H.mul_inv_cancel (by intro hz; have := congrArg re hz; norm_num at this)
  rintro ⟨d, h⟩
  obtain ⟨a, ha, hnu, hs⟩ :=
    (MathlibExt.RingTheory.exists_universal_side_divisor_of_euclidean_function hnf d h).1
  obtain ⟨u, hu, h₁⟩ := hs 2
  obtain ⟨v, hv, h₂⟩ := hs (⟨0,1⟩ : R)
  have h₁ := Int.natAbs_dvd_natAbs.mpr (map_dvd norm h₁)
  have h₂ := Int.natAbs_dvd_natAbs.mpr (map_dvd norm h₂)
  have h3 := Nat.dvd_gcd h₁ h₂
  have hone : (norm a).natAbs ∣ 1 := by
    rcases hu.elim Or.inl (fun h ↦ Or.inr (units h)) with rfl | rfl | rfl <;>
      rcases hv.elim Or.inl (fun h ↦ Or.inr (units h)) with rfl | rfl | rfl <;> exact h3
  apply hnu; rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]; left
  have := Nat.dvd_one.mp hone; have := positive ha; omega

private noncomputable abbrev embed := algebraMap R K
private abbrev integral (z : K) := z ∈ Set.range embed

private lemma row_close (z : K) (b : ℤ) (hb : |z.im - b| ≤ 1 / 3) :
    ∃ m : R, norm (z - embed m) < 1 := by
  let v := z.im - b
  let t := z.re + v/2
  let a := round t
  refine ⟨⟨a,b⟩, ?_⟩
  have hu := abs_le.mp (abs_sub_round t)
  have hv := abs_le.mp hb
  have A : (t-a)^2 ≤ (1/2 : ℚ)^2 := sq_le_sq' hu.1 hu.2
  have B : v^2 ≤ (1 / 3 : ℚ)^2 := sq_le_sq' hv.1 hv.2
  change (z.re-a)*(z.re-a) + 1*(z.re-a)*v - (-5)*v*v < 1
  dsimp only [t] at A; nlinarith

private lemma small {z : K} (hz : ¬integral z) :
    ∃ l m : R, embed l*z - embed m ≠ 0 ∧ norm (embed l*z - embed m) < 1 := by
  let b := round z.im
  let v := z.im - b
  by_cases hv : |v| ≤ 1 / 3
  · obtain ⟨m, hm⟩ := row_close z b hv
    refine ⟨1,m, ?_, ?_⟩
    · simpa using (show z - embed m ≠ 0 from fun he ↦ hz ⟨m,(sub_eq_zero.mp he).symm⟩)
    · simpa using hm
  have hb := abs_le.mp (abs_sub_round z.im)
  let b' := if 0 ≤ v then 2*b+1 else 2*b-1
  have hb' : |((2 : K)*z).im-b'| ≤ 1 / 3 := by
    rw [two_mul, im_add]; dsimp only [b']; split_ifs with h
    · rw [abs_of_nonneg h] at hv
      push_cast; apply abs_le.mpr; dsimp [v,b] at *; constructor <;> linarith
    · rw [abs_of_neg (lt_of_not_ge h)] at hv
      push_cast; apply abs_le.mpr; dsimp [v,b] at *; constructor <;> linarith
  obtain ⟨w, hw⟩ := row_close ((2 : K)*z) b' hb'
  by_cases he : (2 : K)*z - embed w = 0
  swap
  · exact ⟨2,w, by simpa only [map_ofNat] using he, by simpa only [map_ofNat] using hw⟩
  have he := sub_eq_zero.mp he
  rw [two_mul] at he
  have hx := congrArg re he
  have hy := congrArg im he
  change z.re+z.re = (w.re : ℚ) at hx
  change z.im+z.im = (w.im : ℚ) at hy
  have hw₂ : ¬(w.re % 2 = 0 ∧ w.im % 2 = 0) := by
    rintro ⟨ha,hb⟩; apply hz; refine ⟨⟨w.re/2, w.im/2⟩, ?_⟩
    ext
    · change ((w.re/2 : ℤ) : ℚ) = z.re
      have hh : (2 : ℚ)*((w.re/2 : ℤ) : ℚ) = w.re := by
        exact_mod_cast (show 2*(w.re/2) = w.re by omega)
      linarith
    · change ((w.im/2 : ℤ) : ℚ) = z.im
      have hh : (2 : ℚ)*((w.im/2 : ℤ) : ℚ) = w.im := by
        exact_mod_cast (show 2*(w.im/2) = w.im by omega)
      linarith
  have hn : w.norm % 2 = 1 := by
    have hp (a b : ZMod 2) : ¬(a = 0 ∧ b = 0) → a*a + 1*a*b - (-5)*b*b = 1 := by
      revert a b; decide
    have hne : ¬((w.re : ZMod 2) = 0 ∧ (w.im : ZMod 2) = 0) := by
      rintro ⟨ha,hb⟩; apply hw₂; constructor
      · exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha)
      · exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb)
    change w.norm ≡ 1 [ZMOD 2]
    apply (ZMod.intCast_eq_intCast_iff w.norm 1 2).mp
    rw [norm_def]; push_cast; exact hp w.re w.im hne
  have hh : (w.norm : ℚ) = 2*((w.norm / 2 : ℤ) : ℚ) + 1 := by
    exact_mod_cast (show w.norm = 2*(w.norm/2)+1 by omega)
  let l : R := ⟨w.re+w.im,-w.im⟩
  let m : R := ⟨w.norm / 2, 0⟩
  have H : embed l*z-embed m = (⟨1/2,0⟩ : K) := by
    ext
    · change ((w.re+w.im : ℤ) : ℚ)*z.re + (-5)*((-w.im : ℤ) : ℚ)*z.im - ((w.norm/2 : ℤ) : ℚ) = 1/2
      push_cast; nth_rw 1 [norm_def] at hh; push_cast at hh
      linear_combination ((w.re : ℚ)+w.im)*hx/2 + (5*(w.im : ℚ))*hy/2 + hh/2
    · change ((w.re+w.im : ℤ) : ℚ)*z.im + ((-w.im : ℤ) : ℚ)*z.re + 1*((-w.im : ℤ) : ℚ)*z.im - 0 = 0
      push_cast; linear_combination (w.re : ℚ)*hy/2 - (w.im : ℚ)*hx/2
  refine ⟨l,m, ?_, ?_⟩
  · rw [H]; intro hz; have := congrArg re hz; norm_num at this
  · rw [H]; norm_num [norm_def]

private lemma principal : IsPrincipalIdealRing R := by
  apply (MathlibExt.RingTheory.isPrincipalIdealRing_iff_exists_dedekindHasseNorm R).mpr
  refine ⟨fun x ↦ x.norm.natAbs, fun x ↦ ?_, fun x y _ hy hnd ↦ ?_⟩
  · by_cases h : x = 0
    · simp [h]
    · simp [h, (positive h).ne']
  · let z := embed x / embed y
    have hinj := FaithfulSMul.algebraMap_injective R K
    have hfy : embed y ≠ 0 := fun H ↦ hy (hinj (H.trans (map_zero embed).symm))
    have hz : ¬integral z := by
      rintro ⟨m,hm⟩; apply hnd; refine ⟨m,hinj ?_⟩
      change embed m = embed x / embed y at hm
      rw [map_mul, mul_comm]; exact ((eq_div_iff hfy).mp hm).symm
    obtain ⟨l,m,hn,hs⟩ := small hz
    let r := l*x-m*y
    have H : embed r = (embed l*z-embed m)*embed y := by
      simp only [r, z, map_sub, map_mul]; field_simp
    have hr : r ≠ 0 := by intro h; rw [h, map_zero] at H; exact (mul_ne_zero hn hfy) H.symm
    have HH := congrArg norm H
    change norm (algebraMap R K r) = norm ((embed l*z-embed m)*embed y) at HH
    rw [Int.norm_algebraMap_eq, map_mul, show norm (embed y) = ((norm y : ℤ) : ℚ) from
      Int.norm_algebraMap_eq y] at HH
    have hp := positive hy
    have Hlt : norm r < norm y := by
      have Hlt := mul_lt_mul_of_pos_right hs
        (show (0 : ℚ) < ((norm y : ℤ) : ℚ) by exact_mod_cast hp)
      rw [← HH, one_mul] at Hlt; exact_mod_cast Hlt
    refine ⟨l,m, Int.natAbs_pos.mpr (positive hr).ne', ?_⟩
    change r.norm.natAbs < y.norm.natAbs
    have := positive hr; omega

/-- **A principal ideal domain with no Euclidean function.** In $\mathbb Z[\omega]$, where
$\omega^2=\omega-5$ and $\omega=(1+\sqrt{-19})/2$, every ideal is principal. Nevertheless there
is no natural-valued function on nonzero elements that makes every division terminate by strict
decrease of the remainder.

Source: K. Conrad, [*Remarks about Euclidean domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf),
Theorem 5.22, pp. 12–13, and Theorem 5.18 for the universal-side-divisor obstruction. The
Dedekind–Hasse inequality is verified here by rounding one or two times the quotient. -/
public theorem discr_neg_nineteen_principal_not_euclidean :
    let A := QuadraticAlgebra ℤ (-5) 1
    IsDomain A ∧ IsPrincipalIdealRing A ∧ ¬ ∃ d : {z : A // z ≠ 0} → ℕ, ∀ (x b : A) (hb : b ≠ 0),
      ∃ q r : A, x = b*q+r ∧ ∀ hr : r ≠ 0, d ⟨r,hr⟩ < d ⟨b,hb⟩ :=
  ⟨inferInstance, principal, no_division⟩

end QuadraticAlgebra
