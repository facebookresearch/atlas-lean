/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The faces reached by a planar harmonic map

A continuous function satisfying the circle submean inequality cannot attain a maximum at an
interior point of a connected domain without being constant. Applied to scalar projections,
this forces the image of a harmonic map into every supporting hyperplane it touches. In finite
dimension an affinely spanning harmonic image lies in the interior of its own convex hull.
-/

public section

open Set Metric Real InnerProductSpace

namespace HarmonicImageFaces

private theorem circle_strict {g : ℂ → ℝ} {c : ℂ} {r m : ℝ} (hr : 0 ≤ r)
    (hc : ContinuousOn g (sphere c r)) (hle : ∀ z ∈ sphere c r, g z ≤ m)
    {w : ℂ} (hw : w ∈ sphere c r) (hlt : g w < m) : circleAverage g c r < m := by
  have hs : circleMap c r '' Ioc 0 (2 * π) = sphere c r := by
    simpa only [abs_of_nonneg hr] using image_circleMap_Ioc c r
  obtain ⟨t, ht, rfl⟩ := hs ▸ hw
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
    (hc.comp (continuous_circleMap c r).continuousOn (fun θ _ => circleMap_mem_sphere c hr θ))
    (continuousOn_const (c := m)) (fun θ _ => hle _ (circleMap_mem_sphere c hr θ))
    ⟨t, Ioc_subset_Icc_self ht, hlt⟩
  calc circleAverage g c r < circleAverage (fun _ => m) c r := by
         simpa only [circleAverage_def, smul_eq_mul, Function.comp_apply] using
           mul_lt_mul_of_pos_left hi (inv_pos.mpr two_pi_pos)
    _ = m := circleAverage_const ..

/-- **An attained maximum propagates under the circle submean inequality.**
Let $U$ be a connected open subset of the complex plane. Suppose $g:U\to\mathbb R$ is
continuous and attains its maximum at $p\in U$. At every maximizer $c\in U$, suppose $g(c)$
is at most its circle average for all sufficiently small positive radii. Then $g=g(p)$
throughout $U$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6,
Exercise 10.6.6, p. 133. The exercise assumes harmonicity; the submean form is proved here. -/
theorem submean_max {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U) {g : ℂ → ℝ}
    (hc : ContinuousOn g U) {p : ℂ} (hp : p ∈ U) (hmax : IsMaxOn g U p)
    (hm : ∀ c ∈ U, g c = g p → ∃ δ > 0, ∀ r ∈ Ioo 0 δ, g c ≤ circleAverage g c r) :
    EqOn g (fun _ => g p) U := by
  let A := {z ∈ U | g z = g p}
  have ho : IsOpen A := by
    apply Metric.isOpen_iff.mpr; intro c hcA
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU c hcA.1
    obtain ⟨ε, hε, hmean⟩ := hm c hcA.1 hcA.2
    refine ⟨min δ ε, lt_min hδ hε, fun w hw => ?_⟩
    have hwδ : w ∈ ball c δ := (ball_subset_ball (min_le_left δ ε)) hw
    refine ⟨hsub hwδ, ?_⟩
    rcases (hmax (hsub hwδ) : g w ≤ g p).lt_or_eq with hl | he
    · let r := dist w c
      have hr : 0 < r := dist_pos.mpr (fun e => hl.ne (e ▸ hcA.2))
      have hd : closedBall c r ⊆ U := (closedBall_subset_ball (mem_ball.mp hwδ)).trans hsub
      have hsp := sphere_subset_closedBall.trans hd
      have hlt := circle_strict hr.le (hc.mono hsp) (fun z hz => hmax (hsp hz))
        (show w ∈ sphere c r from rfl) hl
      exact (hlt.not_ge (hcA.2 ▸ hmean r ⟨hr, (lt_min_iff.mp (mem_ball.mp hw)).2⟩)).elim
    · exact he
  let B := U ∩ g ⁻¹' Iio (g p)
  have hb : IsOpen B := hc.isOpen_inter_preimage hU isOpen_Iio
  have hdis : Disjoint A B := Set.disjoint_left.mpr fun z hz hb =>
    (show g z < g p from hb.2).ne hz.2
  have hcover : U ⊆ A ∪ B := fun z hz => by
    rcases (hmax hz : g z ≤ g p).lt_or_eq with h | h
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, h⟩
  have h := hconn.subset_left_of_subset_union ho hb hdis hcover ⟨p, hp, hp, rfl⟩
  exact fun z hz => (h hz).2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set ℂ} {f : ℂ → F}

/-- **A harmonic image stays in any supporting hyperplane that it touches.**
Let $U$ be open and connected in the plane and $f:U\to F$ harmonic, with $F$ a real normed
space. If $\ell$ is a continuous linear functional with $\ell(f(z))\le m$ throughout $U$
and $\ell(f(p))=m$ for some $p\in U$, then $\ell(f(z))=m$ throughout $U$.

Source: proved here. -/
theorem supporting_face (hU : IsOpen U) (hconn : IsPreconnected U) (hf : HarmonicOnNhd f U)
    (φ : F →L[ℝ] ℝ) {m : ℝ} (hb : ∀ z ∈ U, φ (f z) ≤ m) {p : ℂ} (hp : p ∈ U)
    (he : φ (f p) = m) : EqOn (φ ∘ f) (fun _ => m) U := by
  have hg := hf.comp_CLM φ
  have h := submean_max hU hconn hg.continuousOn hp (fun z hz => (hb z hz).trans_eq he.symm)
    (fun c hc _ => by
      obtain ⟨δ, hd, hsub⟩ := Metric.isOpen_iff.mp hU c hc
      refine ⟨δ, hd, fun r hr => ?_⟩
      have hh : closedBall c |r| ⊆ U := by
        rw [abs_of_pos hr.1]; exact (closedBall_subset_ball hr.2).trans hsub
      exact (hg.mono hh).circleAverage_eq.symm.le)
  simpa only [Function.comp_apply, he] using h

/-- **An attained norm maximum forces constancy in a strictly convex target.**
Let $U$ be a connected open planar domain and $f:U\to F$ harmonic with values in a strictly
convex real normed space. If $\lVert f\rVert$ attains its maximum on $U$ at $p\in U$, then
$f(z)=f(p)$ for every $z\in U$.

Source: proved here. -/
theorem strict_norm_max [StrictConvexSpace ℝ F] (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : HarmonicOnNhd f U) {p : ℂ} (hp : p ∈ U) (hm : IsMaxOn (norm ∘ f) U p) :
    EqOn f (fun _ => f p) U := by
  obtain ⟨φ, hφ, he⟩ := exists_dual_vector'' ℝ (f p)
  have hb (w : F) : φ w ≤ ‖w‖ := (le_abs_self _).trans ((φ.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hφ))
  have hface := supporting_face hU hconn hf φ (fun z hz => (hb _).trans (hm hz)) hp he
  intro z hz; by_contra hne
  have hg : φ (f z) = ‖f p‖ := hface hz
  have hlt := norm_combo_lt_of_ne (hm hz : ‖f z‖ ≤ ‖f p‖) le_rfl hne
    (by norm_num : 0 < (1/2 : ℝ)) (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
  have h := hb ((1/2 : ℝ) • f z + (1/2 : ℝ) • f p)
  rw [map_add, map_smul, map_smul, hg, he, smul_eq_mul, smul_eq_mul] at h
  change ‖(1 / 2 : ℝ) • f z + (1 / 2 : ℝ) • f p‖ < ‖f p‖ at hlt
  change 1 / 2 * ‖f p‖ + 1 / 2 * ‖f p‖ ≤ _ at h
  linarith only [h, hlt]

/-- **An affinely spanning harmonic image lies in the interior of its own convex hull.**
Let $f:U\to F$ be harmonic on an open connected planar domain, where $F$ is a finite-dimensional
real normed space. If $f(U)$ affinely spans $F$, then every value of $f$ lies in the interior
of the convex hull of $f(U)$, without taking its closure.

Source: proved here. -/
theorem image_interior [FiniteDimensional ℝ F] (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : HarmonicOnNhd f U) (hs : affineSpan ℝ (f '' U) = ⊤) :
    f '' U ⊆ interior (convexHull ℝ (f '' U)) := by
  let C := convexHull ℝ (f '' U)
  have hc : Convex ℝ C := convex_convexHull ..
  have hi : (interior C).Nonempty := hc.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((affineSpan_convexHull _).trans hs)
  rintro _ ⟨p, hp, rfl⟩; by_contra hn
  obtain ⟨φ, hφ, hb⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hn hi
  have h := supporting_face hU hconn hf φ (fun z hz => hb _ (subset_convexHull _ _ ⟨z, hz, rfl⟩))
    hp rfl
  have he : φ.toLinearMap.toAffineMap = AffineMap.const ℝ F (φ (f p)) :=
    AffineMap.ext_on hs (by rintro _ ⟨z, hz, rfl⟩; exact h hz)
  apply hφ; ext x
  have hx := AffineMap.congr_fun he x; have h0 := AffineMap.congr_fun he 0
  change φ x = φ (f p) at hx; change φ 0 = φ (f p) at h0
  change φ x = 0
  simpa only [map_zero] using hx.trans h0.symm

end HarmonicImageFaces
