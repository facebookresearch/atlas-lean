/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.AllenCahnFront
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import MathlibExt.Geometry.Euclidean.RadialBarrier
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hybrid zones in axially symmetric domains

Write `n = d - 1` for the number of transverse dimensions and take coordinate zero as the axis.
The isthmus is open through its aperture; the annular shoulder at the origin is a reflecting wall.
For smooth widenings we keep the wall points in the observation set as in §1.1. Integrals and
interior derivatives use its interior in either case. The weak Neumann condition does not assign a
normal to a corner, or require global square integrability of the step on an infinite cylinder.
-/

@[expose] public section

namespace HybridZone

open Set MeasureTheory
open scoped ContDiff
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSpaceTimeTestFunction)

noncomputable section

/-- For natural `n`, the ambient space is Euclidean space of dimension `n + 1`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, equation (1). -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- For a point `x` of `(n + 1)`-dimensional space, the transverse radius is the square root
of the sum of the squares of its last `n` coordinates (zero if `n = 0`).

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, equation (1) and Figure 1. -/
def transverseRadius {n : ℕ} (x : Space n) : ℝ := Real.sqrt (∑ i : Fin n, ‖x i.succ‖ ^ 2)

/-- For every point in `(n + 1)`-dimensional Euclidean space, its transverse radius is at most
its distance to the origin.

Sources: derived here from the Euclidean norm in Etheridge, Gooding and Letter,
arXiv:2204.00316v1, §1.1, Figure 1. -/
theorem transverseRadius_le_norm {n : ℕ} (x : Space n) : transverseRadius x ≤ ‖x‖ := by
  rw [transverseRadius, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- For real radii `r₀, R₀`, the isthmus contains `x` when its transverse radius is strictly
less than `R₀` on `x₀ < 0` and strictly less than `r₀` on `x₀ ≥ 0`, including the aperture.
The intended geometry has `0 < r₀ < R₀`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, Figure 1. -/
def isthmus (n : ℕ) (r₀ R₀ : ℝ) : Set (Space n) :=
  {x | transverseRadius x < if x 0 < 0 then R₀ else r₀}

/-- For real `H` and real profile `h`, the widening in dimension `n + 1` consists of the
points `x` with transverse radius at most `H + h (-x₀)`, including equality on the wall.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, Theorems 1.9 and 1.10. -/
def widening (n : ℕ) (H : ℝ) (h : ℝ → ℝ) : Set (Space n) :=
  {x | transverseRadius x ≤ H + h (-(x 0))}

/-- In a set `Ω` of `(n + 1)`-dimensional Euclidean space, the cap `Nᵣ` consists of points
in `Ω` on the sphere of radius `r` about the origin, with strictly negative axial coordinate.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, Theorem 1.6 and §2.3. -/
def cap {n : ℕ} (Ω : Set (Space n)) (r : ℝ) : Set (Space n) :=
  {x | x ∈ Ω ∧ ‖x‖ = r ∧ x 0 < 0}

/-- For any `Ω`, radius `r` and point `x`, the unsigned magnitude is the ambient Euclidean
infimum distance to `Nᵣ` (zero for an empty cap in Lean). The definition negates that distance
when `x₀ < 0` and `r < ‖x‖` and leaves it unchanged otherwise; strict negativity also requires
positive distance to the cap.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, Theorem 1.6 and §2.3, (24). -/
def signedCapDistance {n : ℕ} (Ω : Set (Space n)) (r : ℝ) (x : Space n) : ℝ :=
  if x 0 < 0 ∧ r < ‖x‖ then -Metric.infDist x (cap Ω r) else Metric.infDist x (cap Ω r)

/-- For `0 < r < R₀`, any narrow-side radius `r₀`, and any point `x` with `x₀ < 0`,
the signed distance to the isthmus cap equals `r - ‖x‖`, including equality on the cap.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §2.3, equation (24). -/
theorem signedCapDistance_left {n : ℕ} {r R₀ : ℝ} (r₀ : ℝ) {x : Space n}
    (hr : 0 < r) (hR : r < R₀) (hx : x 0 < 0) :
    signedCapDistance (isthmus n r₀ R₀) r x = r - ‖x‖ := by
  have hx' : x ≠ 0 := by intro h; simp [h] at hx
  have hn := norm_pos_iff.mpr hx'
  let y := (r / ‖x‖) • x
  have hy : ‖y‖ = r := by
    simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
  have hy0 : y 0 < 0 := mul_neg_of_pos_of_neg (div_pos hr hn) hx
  have hcap : y ∈ cap (isthmus n r₀ R₀) r := by
    refine ⟨?_, hy, hy0⟩
    change transverseRadius y < if y 0 < 0 then R₀ else r₀
    simpa [hy0] using (transverseRadius_le_norm y).trans_lt (hy.trans_lt hR)
  have hd := EuclideanGeometry.infDist_of_radialProjection_mem (S := cap (isthmus n r₀ R₀) r)
    (r := r) hx' (fun _ h => h.2.1) hcap
  rw [signedCapDistance, hd]
  by_cases hh : r < ‖x‖
  · simp [hx, hh, abs_of_pos (sub_pos.mpr hh)]
  · simp [hx, hh, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hh))]

/-- At every point `x` of the aperture plane (`x₀ = 0`), its radial vector is perpendicular
to the positive axial unit vector, in any dimension `n + 1`. In particular this applies at
the rim of a hemispherical barrier on the flat shoulder of the isthmus.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §2.8, opening paragraph. -/
theorem radial_orthogonal_at_shoulder {n : ℕ} {x : Space n} (hx : x 0 = 0) :
    inner ℝ x (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
  simp [EuclideanSpace.inner_single_right, hx]

/-- If `ν > 0` and `0 < r₀ < min (n/ν) R₀`, then strictly between the aperture and the outer
wall there is a cap radius `r` for which the outward curvature `n/r` exceeds the forcing `ν`.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, Theorems 1.6 and 2.10. -/
theorem exists_subcritical_cap {n : ℕ} {ν r₀ R₀ : ℝ} (hν : 0 < ν) (h₀ : 0 < r₀)
    (h : r₀ < min (n / ν) R₀) : ∃ r : ℝ, r₀ < r ∧ r < R₀ ∧ ν < n / r := by
  obtain ⟨r, h₁, h₂⟩ := exists_between h
  obtain ⟨hc, hR⟩ := lt_min_iff.mp h₂
  exact ⟨r, h₁, hR, (lt_div_iff₀ (h₀.trans h₁)).mpr (by linarith [(lt_div_iff₀ hν).mp hc])⟩

/-- For transverse dimension `n`, forcing `ν`, base radius `H`, and real profile `h`, this is
the real `sInf` over `z > 0` of `H + h(z) - (n/ν) h'(z)/sqrt(1 + h'(z)²)`. Division and
`deriv` are totalized. Real `sInf` is zero for an empty or unbounded-below set; here the set is
nonempty, and for `ν,H > 0` and positive `C¹` profile `h` it is bounded below by `H - n/ν`,
so `sInf` is the genuine infimum.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, (7) and (8). -/
def openingMargin (n : ℕ) (ν H : ℝ) (h : ℝ → ℝ) : ℝ :=
  sInf ((fun z => H + h z - (n / ν) * (deriv h z / Real.sqrt (1 + deriv h z ^ 2))) '' Ioi 0)

/-- If `0 < ν`, `0 < H`, `h` is everywhere positive, and the opening margin is strictly
negative, some `z > 0` and `r < n/ν` satisfy `H + h(z) < r h'(z)/sqrt(1+h'(z)²)` with
`h'(z) > 0`, `r > 0`. No assumption on continuity of the derivative is needed for this
algebraic radius selection; `deriv` is zero at points of nondifferentiability.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §2.8, equations (49) and (51). -/
theorem exists_tilted_barrier {n : ℕ} {ν H : ℝ} {h : ℝ → ℝ} (hν : 0 < ν) (hH : 0 < H)
    (hh : ∀ z, 0 < h z) (hm : openingMargin n ν H h < 0) :
    ∃ z > 0, ∃ r > 0, r < n / ν ∧ 0 < deriv h z ∧
      H + h z < r * (deriv h z / Real.sqrt (1 + deriv h z ^ 2)) := by
  have hnonempty : (Ioi (0 : ℝ)).Nonempty := Set.nonempty_Ioi
  obtain ⟨_, ⟨z, hz, rfl⟩, hneg⟩ := exists_lt_of_csInf_lt (hnonempty.image _) hm
  let s := deriv h z / Real.sqrt (1 + deriv h z ^ 2)
  have hw := add_pos hH (hh z)
  have hgap : H + h z < (n / ν) * s := by simpa [s, sub_neg] using hneg
  have hc : 0 ≤ (n : ℝ) / ν := div_nonneg (Nat.cast_nonneg _) hν.le
  have hs : 0 < s := by
    by_contra! hn
    exact (hw.trans hgap).not_ge (mul_nonpos_of_nonneg_of_nonpos hc hn)
  have hden : 0 < Real.sqrt (1 + deriv h z ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd : 0 < deriv h z := (div_pos_iff_of_pos_right hden).mp hs
  obtain ⟨r, hl, hr⟩ := exists_between ((div_lt_iff₀ hs).mpr hgap)
  exact ⟨z, hz, r, (div_pos hw hs).trans hl, hr, hd, (div_lt_iff₀ hs).mp hl⟩

/-- At a positive wall width `w` and slope `b > 0`, suppose a positive shell radius `r`
satisfies `w < r b / sqrt(1 + b²)`. Then `w < r` and the inward-normal dot product at the
contact in the axial cross-section, `w - b sqrt(r² - w²)`, is strictly negative.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §2.8, equations (51)–(53);
the sign calculation is derived here. -/
theorem obtuse_contact {w b r : ℝ} (hw : 0 < w) (hb : 0 < b) (hr : 0 < r)
    (h : w < r * (b / Real.sqrt (1 + b ^ 2))) :
    w < r ∧ w - b * Real.sqrt (r ^ 2 - w ^ 2) < 0 := by
  have hden : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [← mul_div_assoc, lt_div_iff₀ hden] at h
  have hsq := (sq_lt_sq₀ (mul_pos hw hden).le (mul_pos hr hb).le).mpr h
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hbr : b < Real.sqrt (1 + b ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hwr : w < r := (mul_lt_mul_iff_left₀ hb).mp ((mul_lt_mul_of_pos_left hbr hw).trans h)
  refine ⟨hwr, sub_neg.mpr ?_⟩
  rw [mul_comm b, ← div_lt_iff₀ hb]
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hb)]
  nlinarith

/-- At scale `ε` with forcing `ν`, a solution on `Ω` has values in `[0,1]`, equals the
indicator of `x₀ ≥ 0` at time zero, and is continuous on `Ω` for positive space-time points.
In the interior its space slices are `C²` and `∂ₜu = Δu + reaction(ε,ν,u)` for positive times.
For every smooth compactly supported space-time test `φ`, allowed to meet the wall and time
zero, the flux `∇u·∇φ` is integrable on the interior positive-time cylinder, and the integral
there of `∇u·∇φ - u ∂ₜφ - reaction(ε,ν,u) φ` equals the integral of `u(0) φ(·,0)` on the
interior. This encodes zero normal flux and the initial trace without requiring a normal at
corners or continuity at the jump of the initial step.

Sources: Etheridge, Gooding and Letter, arXiv:2204.00316v1, §1.1, (ACε); the no-flux and
initial conditions are expressed here by integration by parts. -/
def IsOpeningSolution {n : ℕ} (Ω : Set (Space n)) (ε ν : ℝ) (u : ℝ → Space n → ℝ) : Prop :=
  (∀ x ∈ Ω, u 0 x = if 0 ≤ x 0 then 1 else 0) ∧
  (∀ t ≥ 0, ∀ x ∈ Ω, u t x ∈ Icc 0 1) ∧
  ContinuousOn (fun z : Space n × ℝ => u z.2 z.1) (Ω ×ˢ Ioi 0) ∧
  (∀ t > 0, ContDiffOn ℝ 2 (u t) (interior Ω) ∧ ∀ x ∈ interior Ω,
    HasDerivAt (fun τ => u τ x) (Laplacian.laplacian (u t) x + AllenCahn.reaction ε ν (u t x)) t) ∧
  ∀ φ : Space n × ℝ → ℝ, IsSpaceTimeTestFunction univ φ →
    let Q := interior Ω ×ˢ Ioi (0 : ℝ)
    let flux := fun z : Space n × ℝ => ∑ i : Fin (n + 1),
      fderiv ℝ (u z.2) z.1 (EuclideanSpace.single i 1) * fderiv ℝ φ z (EuclideanSpace.single i 1, 0)
    IntegrableOn flux Q ∧
      (∫ z in Q, flux z - u z.2 z.1 * fderiv ℝ φ z (0, 1) -
        AllenCahn.reaction ε ν (u z.2 z.1) * φ z) = ∫ x in interior Ω, u 0 x * φ (x, 0)

end

end HybridZone
