/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower valuation polygons for the twelfth truncated exponential -/

namespace MetaMathlibExt
open Polynomial Finset

private noncomputable abbrev E : ℚ[X] := ∑ i ∈ range 13, C (i.factorial : ℚ)⁻¹ * X^i
private lemma coeff (i : Fin 13) : E.coeff i.val=(i.val.factorial:ℚ)⁻¹ := by
  simp [E,Finset.sum_ite_eq,Finset.mem_range,i.isLt]

private noncomputable def pt (p : ℕ) (i : Fin 13) : ℝ × ℝ :=
  (i.val,(padicValRat p (E.coeff i.val):ℝ))

private lemma edge {s : Set (ℝ × ℝ)} {a b m c : ℝ} (ab : a < b)
    (A : (a, m * a + c) ∈ s) (B : (b, m * b + c) ∈ s) (support : ∀ z ∈ s, m * z.1 + c ≤ z.2)
    {x : ℝ} (hx : a ≤ x) (hy : x ≤ b) :
    IsLeast {y : ℝ | (x,y)∈convexHull ℝ s} (m*x+c) := by
  have below : convexHull ℝ s ⊆ {z : ℝ × ℝ | m*z.1+c≤z.2} := by
    apply convexHull_min (fun z Z ↦ support z Z)
    intro z Z w W u v U V UV
    change m*z.1+c≤z.2 at Z; change m*w.1+c≤w.2 at W
    change m*(u*z.1+v*w.1)+c≤u*z.2+v*w.2
    nlinarith [mul_nonneg U (sub_nonneg.mpr Z),mul_nonneg V (sub_nonneg.mpr W),
      congrArg (fun l : ℝ ↦ l*c) UV]
  refine ⟨?_,fun y Y ↦ below Y⟩
  let u := (b-x)/(b-a); let v := (x-a)/(b-a)
  have pos : 0<b-a := sub_pos.mpr ab
  have U : 0≤u := div_nonneg (sub_nonneg.mpr hy) pos.le
  have V : 0≤v := div_nonneg (sub_nonneg.mpr hx) pos.le
  have uv : u+v=1 := by dsimp [u,v]; field_simp; ring
  have H := convex_convexHull ℝ s (subset_convexHull ℝ s A) (subset_convexHull ℝ s B) U V uv
  have h : u • (a,m*a+c)+v • (b,m*b+c)=(x,m*x+c) := by
    apply Prod.ext
    · change u*a+v*b=x; dsimp [u,v]; field_simp; ring
    · change u*(m*a+c)+v*(m*b+c)=m*x+c; dsimp [u,v]; field_simp; ring
  change (x,m*x+c)∈convexHull ℝ s; rwa [h] at H

private def ordinate (p i : ℕ) : ℤ := -((∑ j ∈ Ico 1 4, i / p^j : ℕ) : ℤ)
private lemma vert (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p ^ 4) (i : Fin 13) :
    pt p i=((i.val:ℝ),(ordinate p i.val:ℝ)) := by
  have L : Nat.log p i.val<4 := lt_of_le_of_lt (Nat.log_mono_right (b:=p)
    (show i.val≤12 by omega)) (Nat.log_lt_of_lt_pow (by decide : (12:ℕ)≠0) (by omega))
  simp only [pt,coeff,padicValRat.inv,padicValRat.of_nat,multiplicity_factorial L,ordinate]

/-- **Two lower Newton polygons of the degree-twelve truncated exponential.**
For the coefficient valuation points of $\sum_{i=0}^{12}X^i/i!$, the lower boundary at two
has vertices $(0,0),(8,-7),(12,-10)$ with slopes $-7/8,-3/4$. At three the vertices are
$(0,0),(9,-4),(12,-5)$ with slopes $-4/9,-1/3$. The minimum is attained at every real
abscissa along each indicated edge of the convex hull.

Source: K. Conrad, [*Irreducibility of truncated exponentials*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/schurtheorem.pdf),
Figures 2–3, pp. 3–4. The explicit vertex coordinates and supporting-line certificates are
derived here. -/
public theorem truncated_exponential_twelve_two_newton_polygons :
    let F : ℚ[X] := ∑ i ∈ range 13, C (i.factorial : ℚ)⁻¹ * X ^ i
    let H (p : ℕ) := convexHull ℝ (Set.range (fun i : Fin 13 ↦
      ((i.val : ℝ), (padicValRat p (F.coeff i.val) : ℝ))))
    ∀ x : ℝ, 0 ≤ x → x ≤ 12 →
      IsLeast {y : ℝ | (x,y) ∈ H 2} (if x ≤ 8 then -7/8*x else -3/4*x-1) ∧
      IsLeast {y : ℝ | (x,y) ∈ H 3} (if x ≤ 9 then -4/9*x else -1/3*x-1) := by
  intro F H x X Y
  have HE (p : ℕ) : H p=convexHull ℝ (Set.range (pt p)) := rfl
  simp only [HE]
  have two := vert 2 (by decide); have three := vert 3 (by decide)
  have line (p : ℕ) [Fact p.Prime] (P : 13≤p^4) (m d c : ℤ) (D : 0<d)
      (bound : ∀ i : Fin 13, m*i.val+c*d≤d*ordinate p i.val) :
      ∀ z∈Set.range (pt p), (m:ℝ)/d*z.1+c≤z.2 := by
    rintro _ ⟨i,rfl⟩; rw [vert p P i]; dsimp only
    have L : (m:ℝ)*i.val+c*d≤d*(ordinate p i.val:ℝ) := by exact_mod_cast bound i
    have pos : 0<(d:ℝ) := by exact_mod_cast D
    field_simp; linarith
  have vals (p i : ℕ) (z : ℤ) (h : ordinate p i=z) : (ordinate p i:ℝ)=z := by rw [h]
  constructor
  · by_cases h : x≤8
    · rw [ite_eq_left h]
      have B := @edge (Set.range (pt 2)) 0 8 (-7/8) 0 (by norm_num)
        ⟨0,by rw [two]; norm_num only [Fin.isValue]; rw [vals _ _ (0) (by decide)]; norm_num⟩
        ⟨8,by rw [two]; norm_num only [Fin.isValue]; rw [vals _ _ (-7) (by decide)]; norm_num⟩
        (by have V := line 2 (by decide) (-7) 8 0 (by decide) (by decide +kernel)
            norm_num only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one] at V
            simpa only [neg_div] using V)
        (x:=x) X h
      simpa only [add_zero,sub_eq_add_neg] using B
    · rw [ite_eq_right h]
      have B := @edge (Set.range (pt 2)) 8 12 (-3/4) (-1) (by norm_num)
        ⟨8,by rw [two]; norm_num only [Fin.isValue]; rw [vals _ _ (-7) (by decide)]; norm_num⟩
        ⟨12,by rw [two]; norm_num only [Fin.isValue]; rw [vals _ _ (-10) (by decide)]; norm_num⟩
        (by have V := line 2 (by decide) (-3) 4 (-1) (by decide) (by decide +kernel)
            norm_num only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one] at V
            simpa only [neg_div] using V)
        (x:=x) (le_of_not_ge h) Y
      simpa only [add_zero,sub_eq_add_neg] using B
  · by_cases h : x≤9
    · rw [ite_eq_left h]
      have B := @edge (Set.range (pt 3)) 0 9 (-4/9) 0 (by norm_num)
        ⟨0,by rw [three]; norm_num only [Fin.isValue]; rw [vals _ _ (0) (by decide)]; norm_num⟩
        ⟨9,by rw [three]; norm_num only [Fin.isValue]; rw [vals _ _ (-4) (by decide)]; norm_num⟩
        (by have V := line 3 (by decide) (-4) 9 0 (by decide) (by decide +kernel)
            norm_num only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one] at V
            simpa only [neg_div] using V)
        (x:=x) X h
      simpa only [add_zero,sub_eq_add_neg] using B
    · rw [ite_eq_right h]
      have B := @edge (Set.range (pt 3)) 9 12 (-1/3) (-1) (by norm_num)
        ⟨9,by rw [three]; norm_num only [Fin.isValue]; rw [vals _ _ (-4) (by decide)]; norm_num⟩
        ⟨12,by rw [three]; norm_num only [Fin.isValue]; rw [vals _ _ (-5) (by decide)]; norm_num⟩
        (by have V := line 3 (by decide) (-1) 3 (-1) (by decide) (by decide +kernel)
            norm_num only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one] at V
            simpa only [neg_div] using V)
        (x:=x) (le_of_not_ge h) Y
      simpa only [add_zero,sub_eq_add_neg] using B

end MetaMathlibExt
