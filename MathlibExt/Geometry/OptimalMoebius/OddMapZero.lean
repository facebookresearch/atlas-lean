/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Odd maps on a band have a zero

Let $F$ be a continuous map from the band $\mathbb{R} \times [0, 1]$ to the plane with
$F(c, 0) = (1, 0)$, $F(c, 1) = (-1, 0)$ and $F(c + d a, 1 - d) = -F(c, d)$. Then $F$ vanishes
at some $(c, d)$ with $0 < d < 1$. This is the topological core of Lemma T in R. E. Schwartz,
*The optimal paper Moebius band*, Ann. of Math. 201 (2025).

The proof is a winding argument. If $F$ has no zero, lift $F$ through the covering
$\exp : \mathbb{C} \to \mathbb{C} \setminus \{0\}$ on the square
$(t, r) \mapsto (r (1 - t) a, t)$. The lift is constant on the edge $t = 0$ and on the edge
$t = 1$, so the lifts of $d \mapsto F(0, d)$ and of $d \mapsto F((1 - d) a, d)$ change by the
same amount. Oddness makes the second change the negative of the first, so both vanish, while
$F(0, 0) = 1$ and $F(0, 1) = -1$ force an odd multiple of $\pi i$.

## Main results

* `exists_zero_of_odd_on_band_complex`: the statement for maps to `ℂ`.
* `exists_zero_of_odd_on_band_real`: the statement for a pair of real functions.
* `exists_zero_of_odd_on_band`: the statement for maps to `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace MathlibExt.Geometry.OptimalMoebius

open unitInterval Real

/-- Two continuous lifts through `Complex.exp` of the same path on `[0, 1]` differ by a
constant. -/
private lemma sub_eq_sub_of_exp_eq {u v : I → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t, Complex.exp (u t) = Complex.exp (v t)) (s t : I) : u s - v s = u t - v t := by
  have hm : ∀ t, u t - v t ∈ AddSubgroup.zmultiples (2 * π * Complex.I) := fun t ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h t)
    exact ⟨n, by simp only [zsmul_eq_mul]; rw [hn]; ring⟩
  have hc : Continuous fun t ↦ (⟨u t - v t, hm t⟩ : AddSubgroup.zmultiples (2 * π * Complex.I)) :=
    (hu.sub hv).subtype_mk _
  exact congrArg Subtype.val (hc.isConst_of_preconnectedSpace s t)

/-- **Odd maps on a band vanish, complex form.** Let `F : ℝ × ℝ → ℂ` be continuous on the band
`ℝ × [0, 1]`, equal to `1` on the line `d = 0` and to `-1` on the line `d = 1`, and odd with
respect to the glide `(c, d) ↦ (c + d a, 1 - d)`. Then `F` vanishes at a point with
`0 < d < 1`. -/
theorem exists_zero_of_odd_on_band_complex {a : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Set.univ ×ˢ Set.Icc 0 1)) (h0 : ∀ c, F (c, 0) = 1)
    (h1 : ∀ c, F (c, 1) = -1)
    (hodd : ∀ c, ∀ d ∈ Set.Icc (0 : ℝ) 1, F (c + d * a, 1 - d) = -F (c, d)) :
    ∃ c, ∃ d ∈ Set.Ioo (0 : ℝ) 1, F (c, d) = 0 := by
  suffices ∃ c, ∃ d ∈ Set.Icc (0 : ℝ) 1, F (c, d) = 0 by
    obtain ⟨c, d, hd, hz⟩ := this
    refine ⟨c, d, ⟨lt_of_le_of_ne hd.1 ?_, lt_of_le_of_ne hd.2 ?_⟩, hz⟩
    · rintro rfl; simp [h0] at hz
    · rintro rfl; simp [h1] at hz
  by_contra hne
  push Not at hne
  -- The square `(t, r) ↦ (r (1 - t) a, t)` deforms the segment `c = 0` into the segment from
  -- `(a, 0)` to `(0, 1)`, keeping the edge `t = 0` on the line `d = 0` and fixing `t = 1`.
  let φ : I × I → ℝ × ℝ := fun p ↦ ((p.2 : ℝ) * (1 - p.1) * a, p.1)
  have hφ : Continuous φ := by fun_prop
  let H : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨F (φ p), hne _ _ p.1.2⟩,
      (hF.comp_continuous hφ fun p ↦ ⟨trivial, p.1.2⟩).subtype_mk _⟩
  have H0 : ∀ r, H (0, r) =
      ⟨Complex.exp ((ContinuousMap.const I (0 : ℂ)) r), Complex.exp_ne_zero _⟩ :=
    fun r ↦ Subtype.ext (by simp [H, φ, h0])
  set L := Complex.isCoveringMap_exp.liftHomotopy H (.const I 0) H0
  have hL : ∀ p, Complex.exp (L p) = F (φ p) := fun p ↦
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H _ H0) p)
  have hL0 : ∀ r, L (0, r) = 0 := Complex.isCoveringMap_exp.liftHomotopy_zero H _ H0
  -- On the edge `t = 1` the lift takes values in `π i + 2 π i ℤ`, so it is constant.
  have htop := sub_eq_sub_of_exp_eq (u := fun r ↦ L (1, r)) (v := fun _ ↦ (π * Complex.I : ℂ))
    (by fun_prop) continuous_const (fun r ↦ by simp [hL, φ, h1, Complex.exp_pi_mul_I]) 0 1
  -- On the edge `r = 1` the lift is a lift of `t ↦ -F (0, 1 - t)`, as is the reversed edge
  -- `r = 0` shifted by `π i`.
  have hside := sub_eq_sub_of_exp_eq (u := fun t ↦ L (t, 1))
    (v := fun t ↦ L (σ t, 0) + π * Complex.I)
    (by fun_prop) (by fun_prop) (fun t ↦ by
      have := hodd 0 (1 - t) ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
      simp only [zero_add, sub_sub_cancel] at this
      simp [hL, φ, Complex.exp_add, Complex.exp_pi_mul_I, this]) 0 1
  simp only [symm_zero, symm_one, hL0] at htop hside
  have h10 : L (1, 0) = 0 := by linear_combination (htop - hside) / 2
  have := hL (1, 0)
  simp [h10, φ, h1] at this
  norm_num at this

/-- **Odd maps on a band vanish, two real functions.** If `g` and `h` are continuous on the band
`ℝ × [0, 1]`, `(g, h) = (1, 0)` on the line `d = 0`, `(g, h) = (-1, 0)` on the line `d = 1`, and
both are odd with respect to the glide `(c, d) ↦ (c + d a, 1 - d)`, then `g` and `h` vanish
together at a point with `0 < d < 1`. -/
theorem exists_zero_of_odd_on_band_real {a : ℝ} {g h : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Set.univ ×ˢ Set.Icc 0 1))
    (hh : ContinuousOn h (Set.univ ×ˢ Set.Icc 0 1))
    (hg0 : ∀ c, g (c, 0) = 1) (hh0 : ∀ c, h (c, 0) = 0)
    (hg1 : ∀ c, g (c, 1) = -1) (hh1 : ∀ c, h (c, 1) = 0)
    (hgodd : ∀ c, ∀ d ∈ Set.Icc (0 : ℝ) 1, g (c + d * a, 1 - d) = -g (c, d))
    (hhodd : ∀ c, ∀ d ∈ Set.Icc (0 : ℝ) 1, h (c + d * a, 1 - d) = -h (c, d)) :
    ∃ c, ∃ d ∈ Set.Ioo (0 : ℝ) 1, g (c, d) = 0 ∧ h (c, d) = 0 := by
  obtain ⟨c, d, hd, hz⟩ := exists_zero_of_odd_on_band_complex (a := a)
    (F := fun p ↦ (g p : ℂ) + h p * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn hg).add
      ((Complex.continuous_ofReal.comp_continuousOn hh).mul continuousOn_const))
    (fun c ↦ by simp [hg0, hh0]) (fun c ↦ by simp [hg1, hh1])
    (fun c d hd ↦ by simp only [hgodd c d hd, hhodd c d hd]; push_cast; ring)
  exact ⟨c, d, hd, by simpa [Complex.ext_iff] using hz⟩

/-- **Odd maps on a band vanish.** Let `F : ℝ × ℝ → ℝ²` be continuous on the band
`ℝ × [0, 1]`, equal to `(1, 0)` on the line `d = 0` and to `(-1, 0)` on the line `d = 1`, and
odd with respect to the glide `(c, d) ↦ (c + d a, 1 - d)`. Then `F` vanishes at a point with
`0 < d < 1`. This is the topological core of Schwartz's Lemma T. -/
theorem exists_zero_of_odd_on_band {a : ℝ} {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hF : ContinuousOn F (Set.univ ×ˢ Set.Icc 0 1)) (h0 : ∀ c, F (c, 0) = !₂[1, 0])
    (h1 : ∀ c, F (c, 1) = !₂[-1, 0])
    (hodd : ∀ c, ∀ d ∈ Set.Icc (0 : ℝ) 1, F (c + d * a, 1 - d) = -F (c, d)) :
    ∃ c, ∃ d ∈ Set.Ioo (0 : ℝ) 1, F (c, d) = 0 := by
  have hc (i : Fin 2) : ContinuousOn (fun p ↦ F p i) (Set.univ ×ˢ Set.Icc 0 1) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hF
  obtain ⟨c, d, hd, hg, hh⟩ := exists_zero_of_odd_on_band_real (a := a) (hc 0) (hc 1)
    (fun c ↦ by simp [h0]) (fun c ↦ by simp [h0]) (fun c ↦ by simp [h1]) (fun c ↦ by simp [h1])
    (fun c d hd ↦ by simp [hodd c d hd]) (fun c d hd ↦ by simp [hodd c d hd])
  refine ⟨c, d, hd, ?_⟩
  ext i
  fin_cases i <;> simpa

end MathlibExt.Geometry.OptimalMoebius
