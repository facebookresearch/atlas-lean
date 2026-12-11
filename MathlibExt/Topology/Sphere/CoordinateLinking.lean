/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Complex.Tietze

/-!
# Disk fillings of linked coordinate spheres

For two finite-dimensional real normed spaces, the two coordinate spheres in the boundary of
an `ℓ²` product ball cannot bound disjoint disks inside that ball. We first prove intersection
with fixed boundary parameters, without any injectivity assumption on the fillings. A boundary
reparametrization is then extended to the whole disk.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.B,
  p. 176. The Euclidean embedded-disk obstruction is posed as an exercise in Exercise 4(b).
  Page numbers here are those of that edition.
-/

public noncomputable section

open Metric WithLp Set

namespace CoordinateSphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev D (E : Type*) [NormedAddCommGroup E] := closedBall (0 : E) 1
private abbrev S (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev W (E F : Type*) := WithLp 2 (E × F)

private def clip (x : E) : D E :=
  ⟨(max 1 ‖x‖)⁻¹ • x, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul_of_nonneg (by positivity), ← div_eq_inv_mul]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left ..))).mpr (le_max_right ..))⟩

@[local fun_prop] private lemma continuous_clip : Continuous (clip (E := E)) := by
  apply Continuous.subtype_mk
  fun_prop (disch := exact fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left ..)).ne')

private lemma clip_of_le {x : E} (hx : ‖x‖ ≤ 1) : (clip x).val = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  simp [max_eq_left hx]

private lemma clip_interior {x : E} (hx : ‖(clip x).val‖ < 1) : (clip x).val = x := by
  apply clip_of_le
  by_contra! h
  have he : ‖(clip x).val‖ = 1 := by
    change ‖(max 1 ‖x‖)⁻¹ • x‖ = 1
    rw [max_eq_right h.le, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)]
  linarith

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Disk fillings of the two parametrized coordinate spheres intersect.** Let $E,F$ be
finite-dimensional real normed spaces and $D(V)$ the closed unit ball. Suppose continuous
maps $f:D(E)\to D(E\oplus_2 F)$ and $g:D(F)\to D(E\oplus_2 F)$ satisfy $f(x)=(x,0)$
for $\|x\|=1$ and $g(y)=(0,y)$ for $\|y\|=1$. Then $f(x)=g(y)$ for some $x,y$.
Neither filling need be injective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176. The obstruction for disjoint embedded Euclidean disks is posed
as an exercise in Exercise 4(b). The continuous-filling version is derived here. -/
theorem fillings_intersect
    (f : C(closedBall (0 : E) 1, closedBall (0 : WithLp 2 (E × F)) 1))
    (g : C(closedBall (0 : F) 1, closedBall (0 : WithLp 2 (E × F)) 1))
    (hf : ∀ x, ‖x.val‖ = 1 → (f x).val = toLp 2 (x.val, 0))
    (hg : ∀ y, ‖y.val‖ = 1 → (g y).val = toLp 2 (0, y.val)) :
    ∃ x y, f x = g y := by
  let K := (D E : Set E) ×ˢ (D F : Set F)
  let u (z : E × F) := z.1 - (f (clip z.1)).val.fst + (g (clip z.2)).val.fst
  let v (z : E × F) := z.2 - (g (clip z.2)).val.snd + (f (clip z.1)).val.snd
  let T (z : E × F) := ((clip (u z)).val, (clip (v z)).val)
  have hT : Continuous T := by
    dsimp only [T, u, v]
    fun_prop (disch := exact continuous_clip)
  obtain ⟨z, hz, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : F) 1))
    ((convex_closedBall (0 : E) 1).prod (convex_closedBall (0 : F) 1))
    (show K.Nonempty from ⟨(0,0), by simp [K,D]⟩) hT.continuousOn
    (fun z _ => ⟨(clip (u z)).property, (clip (v z)).property⟩)
  let x : D E := clip z.1
  let y : D F := clip z.2
  have hx : x.val = z.1 := clip_of_le (mem_closedBall_zero_iff.mp hz.1)
  have hy : y.val = z.2 := clip_of_le (mem_closedBall_zero_iff.mp hz.2)
  have he₁ : (clip (u z)).val = z.1 := congrArg Prod.fst he
  have he₂ : (clip (v z)).val = z.2 := congrArg Prod.snd he
  have h₁ : (clip (u z)).val = u z := by
    rcases (mem_closedBall_zero_iff.mp hz.1).lt_or_eq with h | h
    · exact clip_interior (he₁ ▸ h)
    · have eq : u z = (g y).val.fst := by
        change z.1 - (f x).val.fst + (g y).val.fst = _
        rw [hf x ((congrArg norm hx).trans h), toLp_fst, hx, sub_self, zero_add]
      apply clip_of_le; rw [eq]
      exact (WithLp.norm_fst_le (p := 2) (α := E) (β := F) (g y).val).trans
        (mem_closedBall_zero_iff.mp (g y).property)
  have h₂ : (clip (v z)).val = v z := by
    rcases (mem_closedBall_zero_iff.mp hz.2).lt_or_eq with h | h
    · exact clip_interior (he₂ ▸ h)
    · have eq : v z = (f x).val.snd := by
        change z.2 - (g y).val.snd + (f x).val.snd = _
        rw [hg y ((congrArg norm hy).trans h), toLp_snd, hy, sub_self, zero_add]
      apply clip_of_le; rw [eq]
      exact (WithLp.norm_snd_le (p := 2) (α := E) (β := F) (f x).val).trans
        (mem_closedBall_zero_iff.mp (f x).property)
  refine ⟨x, y, Subtype.ext (ofLp_injective 2 (Prod.ext ?_ ?_))⟩
  · exact (add_right_inj (z.1 - (f x).val.fst)).mp (show z.1 - (f x).val.fst + (f x).val.fst =
        z.1 - (f x).val.fst + (g y).val.fst from
      (sub_add_cancel ..).trans (he₁.symm.trans h₁))
  · exact ((add_right_inj (z.2 - (g y).val.snd)).mp (show z.2 - (g y).val.snd + (g y).val.snd =
        z.2 - (g y).val.snd + (f x).val.snd from
      (sub_add_cancel ..).trans (he₂.symm.trans h₂))).symm

/-- **First coordinate sphere in the closed product ball.** For real normed spaces $E,F$,
a unit vector $x\in E$ is sent to $(x,0)$ in the closed unit ball of $E\oplus_2 F$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176, for the Euclidean subspheres in the question posed as an
exercise in Exercise 4(b). The normed-space formulation is derived here. -/
@[expose] def leftBoundary (F : Type*) [NormedAddCommGroup F] (x : sphere (0 : E) 1) :
    closedBall (0 : WithLp 2 (E × F)) 1 :=
  ⟨toLp 2 (x.val, 0), mem_closedBall_zero_iff.mpr (by
    have h := prod_norm_sq_eq_of_L2 (toLp 2 (x.val, (0 : F)))
    simp only [toLp_fst, toLp_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      norm_eq_of_mem_sphere, one_pow] at h
    nlinarith [norm_nonneg (toLp 2 (x.val, (0 : F)))])⟩

/-- **Second coordinate sphere in the closed product ball.** For real normed spaces $E,F$,
a unit vector $y\in F$ is sent to $(0,y)$ in the closed unit ball of $E\oplus_2 F$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176, for the Euclidean subspheres in the question posed as an
exercise in Exercise 4(b). The normed-space formulation is derived here. -/
@[expose] def rightBoundary (E : Type*) [NormedAddCommGroup E] (y : sphere (0 : F) 1) :
    closedBall (0 : WithLp 2 (E × F)) 1 :=
  ⟨toLp 2 (0, y.val), mem_closedBall_zero_iff.mpr (by
    have h := prod_norm_sq_eq_of_L2 (toLp 2 ((0 : E), y.val))
    simp only [toLp_fst, toLp_snd, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      norm_eq_of_mem_sphere, one_pow] at h
    nlinarith [norm_nonneg (toLp 2 ((0 : E), y.val))])⟩

private abbrev bdry : S E → D E := Set.inclusion sphere_subset_closedBall

private lemma liftBoundary {Y : Type*} [TopologicalSpace Y] (f : C(D E, Y))
    (hf : Topology.IsEmbedding f) (i : C(S E, Y)) (hi : range i ⊆ range f) :
    ∃ h : C(D E, D E), ∀ x : S E, f (h (bdry x)) = i x := by
  let e := hf.toHomeomorph
  let j : C(S E, D E) := (e.symm : C(range f, D E)).comp
    ⟨fun x => ⟨i x, hi (mem_range_self x)⟩, i.continuous.subtype_mk _⟩
  have hb : Topology.IsClosedEmbedding (bdry (E := E)) :=
    (continuous_inclusion sphere_subset_closedBall).isClosedEmbedding (Set.inclusion_injective _)
  have := Metric.instTietzeExtensionClosedBall ℝ (0 : E) one_pos
  obtain ⟨h, he⟩ := j.exists_extension' hb
  refine ⟨h, fun x => ?_⟩
  change f ((h ∘ bdry) x) = i x
  rw [he]
  exact congrArg Subtype.val (e.apply_symm_apply (⟨i x, hi (mem_range_self x)⟩ : range f))

/-- **Disks spanning the two coordinate spheres in a product ball cannot be disjoint.**
Let $E,F$ be finite-dimensional real normed spaces. Suppose the images of two embedded closed
disks, parametrized by $D(E)$ and $D(F)$ inside $D(E\oplus_2 F)$, contain respectively the
coordinate spheres $S(E)\times\{0\}$ and $\{0\}\times S(F)$. Then the images intersect.
In particular they cannot be disjoint when these spheres are their respective boundaries;
no boundary parametrization or orientation has to be prescribed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, p. 176. The result for Euclidean disks with the specified boundary images
is posed as an exercise in Exercise 4(b). The containment hypothesis and normed-space form
are derived here. -/
theorem embedded_disks_intersect
    (f : C(closedBall (0 : E) 1, closedBall (0 : WithLp 2 (E × F)) 1))
    (g : C(closedBall (0 : F) 1, closedBall (0 : WithLp 2 (E × F)) 1))
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (hE : range (leftBoundary (E := E) F) ⊆ range f)
    (hF : range (rightBoundary (F := F) E) ⊆ range g) : (range f ∩ range g).Nonempty := by
  let i : C(S E, D (W E F)) := ⟨leftBoundary F, by unfold leftBoundary; fun_prop⟩
  let j : C(S F, D (W E F)) := ⟨rightBoundary E, by unfold rightBoundary; fun_prop⟩
  obtain ⟨u, hu⟩ := liftBoundary f hf i hE
  obtain ⟨v, hv⟩ := liftBoundary g hg j hF
  obtain ⟨x,y,he⟩ := fillings_intersect (f.comp u) (g.comp v)
    (fun x hx => congrArg Subtype.val (hu ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩))
    (fun y hy => congrArg Subtype.val (hv ⟨y.val, mem_sphere_zero_iff_norm.mpr hy⟩))
  exact ⟨f (u x), mem_range_self _, ⟨v y, he.symm⟩⟩

end CoordinateSphere
