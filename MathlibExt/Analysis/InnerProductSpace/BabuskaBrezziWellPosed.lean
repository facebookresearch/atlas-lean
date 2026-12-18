/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
public import MathlibExt.Analysis.InnerProductSpace.BanachNecasBabuska
import MathlibExt.Analysis.InnerProductSpace.ClosedRangeAdjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Well-posedness of mixed saddle-point equations

The closed range of the flipped coupling represents precisely the functionals annihilating the
constraint kernel. Its inverse on its range gives a norm-controlled lift for the constraint datum.
Banach–Nečas–Babuška solves the remaining equation on the kernel. For necessity, well-posedness
implies surjectivity of the coupling and bijectivity of the kernel form. The proof retains both
explicit stability constants and applies also to zero spaces.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

open BanachNecasBabuska ContinuousLinearMap
open scoped RealInnerProductSpace

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private theorem flip_sharp_adjoint (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    bilinearFormSharp b.flip = (bilinearFormSharp b).adjoint := by
  apply ContinuousLinearMap.ext
  intro p
  apply (InnerProductSpace.toDual ℝ V).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [toDual_bilinearFormSharp, flip_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_comm ((bilinearFormSharp b).adjoint p) v, adjoint_inner_right,
    bilinearFormSharp_apply]

private theorem sharp_kernel (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    (bilinearFormSharp b).ker = LinearMap.ker b.toLinearMap := by
  ext v
  change bilinearFormSharp b v = 0 ↔ b v = 0
  calc
    bilinearFormSharp b v = 0 ↔ ‖bilinearFormSharp b v‖ = 0 := norm_eq_zero.symm
    _ ↔ b v = 0 := by rw [norm_bilinearFormSharp_apply, norm_eq_zero]

private theorem range_flip_sharp (b : V →L[ℝ] Q →L[ℝ] ℝ) (hb : IsInfSup b.flip) :
    (bilinearFormSharp b.flip).range = (LinearMap.ker b.toLinearMap)ᗮ := by
  let S := bilinearFormSharp b.flip
  haveI : CompleteSpace S.range := (sharp_isClosed_range hb).completeSpace_coe
  have horth : S.rangeᗮ = LinearMap.ker b.toLinearMap := by
    change (bilinearFormSharp b.flip).rangeᗮ = _
    rw [ContinuousLinearMap.orthogonal_range, flip_sharp_adjoint, adjoint_adjoint, sharp_kernel]
  calc
    S.range = S.rangeᗮᗮ := (Submodule.orthogonal_orthogonal _).symm
    _ = _ := by rw [horth]

-- A lower bound for the flipped form identifies every functional vanishing on the kernel.
private theorem multiplier_of_annihilates (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hb : ∀ p, β * ‖p‖ ≤ ‖b.flip p‖) (F : V →L[ℝ] ℝ)
    (hF : ∀ v : LinearMap.ker b.toLinearMap, F (v : V) = 0) :
    ∃ p, b.flip p = F ∧ ‖p‖ ≤ β⁻¹ * ‖F‖ := by
  let d := InnerProductSpace.toDual ℝ V
  let z := d.symm F
  have hdz : d z = F := d.apply_symm_apply F
  have hz : z ∈ (LinearMap.ker b.toLinearMap)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    calc
      ⟪v, z⟫_ℝ = ⟪z, v⟫_ℝ := real_inner_comm _ _
      _ = d z v := by exact (InnerProductSpace.toDual_apply_apply z v).symm
      _ = 0 := by rw [hdz]; exact hF ⟨v, hv⟩
  rw [← range_flip_sharp b ⟨β, hβ, hb⟩] at hz
  obtain ⟨p, hp⟩ := hz
  have hp' : bilinearFormSharp b.flip p = z := hp
  refine ⟨p, ?_, (le_inv_mul_iff₀ hβ).mpr ?_⟩
  · rw [← toDual_bilinearFormSharp b.flip p, hp']
    exact hdz
  · calc
      β * ‖p‖ ≤ ‖b.flip p‖ := hb p
      _ = ‖bilinearFormSharp b.flip p‖ := (norm_bilinearFormSharp_apply _ _).symm
      _ = ‖F‖ := by rw [hp']; exact LinearIsometryEquiv.norm_map d.symm F

-- Use the dual of the inverse of the Riesz operator on its closed range to lift g.
private theorem lift_constraint (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ} (hβ : 0 < β)
    (hb : ∀ p, β * ‖p‖ ≤ ‖b.flip p‖) (g : Q →L[ℝ] ℝ) :
    ∃ u, b u = g ∧ ‖u‖ ≤ β⁻¹ * ‖g‖ := by
  let S := bilinearFormSharp b.flip
  let R := S.range
  have hInf : IsInfSup b.flip := ⟨β, hβ, hb⟩
  haveI : CompleteSpace R := (sharp_isClosed_range hInf).completeSpace_coe
  let T : Q →L[ℝ] R := S.codRestrict R (fun p => ⟨p, rfl⟩)
  have hS : Function.Injective S := LinearMap.ker_eq_bot.mp (sharp_ker_eq_bot hInf)
  have hT : Function.Injective T := fun _ _ h => hS (congrArg Subtype.val h)
  have honto : Function.Surjective T := by
    intro r
    obtain ⟨p, hp⟩ := r.property
    exact ⟨p, Subtype.ext hp⟩
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT)
    (LinearMap.range_eq_top.mpr honto)
  have he (p : Q) : ((e p : R) : V) = S p := by
    have hp : e p = T p := congrFun (ContinuousLinearEquiv.coeFn_ofBijective T _ _) p
    rw [hp] <;> rfl
  have hnorm (r : R) : ‖e.symm r‖ ≤ β⁻¹ * ‖r‖ := by
    apply (le_inv_mul_iff₀ hβ).mpr
    calc
      β * ‖e.symm r‖ ≤ ‖b.flip (e.symm r)‖ := hb _
      _ = ‖S (e.symm r)‖ := (norm_bilinearFormSharp_apply _ _).symm
      _ = ‖r‖ := by rw [← he, e.apply_symm_apply] <;> rfl
  let F : R →L[ℝ] ℝ := g.comp e.symm.toContinuousLinearMap
  have hF : ‖F‖ ≤ β⁻¹ * ‖g‖ := by
    apply (ContinuousLinearMap.opNorm_le_iff (by positivity)).mpr
    intro r
    calc
      ‖F r‖ ≤ ‖g‖ * ‖e.symm r‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (β⁻¹ * ‖r‖) := mul_le_mul_of_nonneg_left (hnorm r) (norm_nonneg _)
      _ = (β⁻¹ * ‖g‖) * ‖r‖ := by ring
  let d := InnerProductSpace.toDual ℝ R
  let r := d.symm F
  have hdr : d r = F := d.apply_symm_apply F
  refine ⟨(r : V), ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro p
    calc
      b (r : V) p = ⟪S p, (r : V)⟫_ℝ := (bilinearFormSharp_apply b.flip p (r : V)).symm
      _ = ⟪e p, r⟫_ℝ := by rw [← he p] <;> rfl
      _ = d r (e p) := by rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      _ = g p := by rw [hdr]; simp [F]
  · change ‖d.symm F‖ ≤ β⁻¹ * ‖g‖
    rwa [LinearIsometryEquiv.norm_map]

private theorem lower_of_closed_range {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : E →L[ℝ] F) (hinj : Function.Injective D) (hclosed : IsClosed (Set.range D)) :
    ∃ c > (0 : ℝ), ∀ x, c * ‖x‖ ≤ ‖D x‖ := by
  obtain ⟨C, hC⟩ := D.antilipschitz_of_injective_of_isClosed_range hinj hclosed
  have hpos : 0 < 1 + (C : ℝ) := by positivity
  refine ⟨(1 + (C : ℝ))⁻¹, inv_pos.mpr hpos, fun x => (inv_mul_le_iff₀ hpos).mpr ?_⟩
  have hx := hC.le_mul_dist x 0
  simp only [dist_zero_right, map_zero] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private theorem flip_bound_of_surjective (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (hb : Function.Surjective b) : IsInfSup b.flip := by
  let D := bilinearFormSharp b
  have hD : Function.Surjective D := by
    intro q
    obtain ⟨v, hv⟩ := hb (InnerProductSpace.toDual ℝ Q q)
    refine ⟨v, (InnerProductSpace.toDual ℝ Q).injective ?_⟩
    rwa [toDual_bilinearFormSharp]
  have htop : D.range = ⊤ := LinearMap.range_eq_top.mpr hD
  have hclosed : IsClosed (D.range : Set Q) := by rw [htop]; exact isClosed_univ
  have hker : D.adjoint.ker = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range D, htop, Submodule.top_orthogonal_eq_bot]
  have haclosed : IsClosed (Set.range D.adjoint) := by
    rw [ContinuousLinearMap.setRange_eq_coe_linearMap_range]
    exact ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range D hclosed
  obtain ⟨β, hβ, h⟩ := lower_of_closed_range D.adjoint (LinearMap.ker_eq_bot.mp hker) haclosed
  refine ⟨β, hβ, fun p => ?_⟩
  have hp := h p
  change β * ‖p‖ ≤ ‖(bilinearFormSharp b).adjoint p‖ at hp
  rw [← flip_sharp_adjoint, norm_bilinearFormSharp_apply] at hp
  exact hp

private theorem conditions_of_well_posed
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (h : ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ), ∃! z : V × Q, IsSolution a b f g z.1 z.2) :
    IsInfSup (kernelForm a b) ∧ IsNondegenerate (kernelForm a b) ∧ IsInfSup b.flip := by
  let K := LinearMap.ker b.toLinearMap
  haveI : CompleteSpace K := b.isClosed_ker.completeSpace_coe
  have hB : Function.Surjective b := by
    intro g
    obtain ⟨⟨u, p⟩, hs, _⟩ := h 0 g
    exact ⟨u, ContinuousLinearMap.ext hs.2⟩
  obtain ⟨β, hβ, hb⟩ := flip_bound_of_surjective b hB
  have honto : Function.Surjective (kernelForm a b) := by
    intro F
    let Fext : V →L[ℝ] ℝ := F.comp K.orthogonalProjectionOnto
    obtain ⟨⟨u, p⟩, hs, _⟩ := h Fext 0
    have hu : b u = 0 := ContinuousLinearMap.ext hs.2
    refine ⟨⟨u, hu⟩, ContinuousLinearMap.ext (fun w => ?_)⟩
    have hw : b (w : V) = 0 := w.property
    have hp : a u (w : V) = Fext (w : V) := by
      have hh := hs.1 (w : V)
      rwa [hw, zero_apply, add_zero] at hh
    change a u (w : V) = F w
    have hproj : K.orthogonalProjectionOnto (w : V) = w :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    change a u (w : V) = F (K.orthogonalProjectionOnto (w : V)) at hp
    rwa [hproj] at hp
  have hinj : Function.Injective (kernelForm a b) := by
    intro v w hvw
    let k : K := v - w
    have hk : kernelForm a b k = 0 := by dsimp [k]; rw [map_sub, hvw, sub_self]
    have hb0 : b (k : V) = 0 := k.property
    have hF (x : K) : (-a (k : V)) (x : V) = 0 := by
      have hx := DFunLike.congr_fun hk x
      simpa only [kernelForm_apply, zero_apply, neg_apply, neg_eq_zero] using hx
    obtain ⟨p, hp, _⟩ := multiplier_of_annihilates b hβ hb (-a (k : V)) hF
    have hSol : IsSolution a b 0 0 (k : V) p := by
      constructor
      · intro y
        have hy := DFunLike.congr_fun hp y
        simp only [flip_apply, neg_apply] at hy
        rw [hy, add_neg_cancel, zero_apply]
      · intro q
        rw [hb0]
    have hzero : IsSolution a b 0 0 0 0 := by
      constructor <;> intro x <;> simp
    obtain ⟨z, _, huniq⟩ := h 0 0
    have he : ((k : V), p) = ((0 : V), (0 : Q)) :=
      (huniq _ hSol).trans (huniq _ hzero).symm
    have hk0 : k = 0 := Subtype.ext (congrArg Prod.fst he)
    exact sub_eq_zero.mp hk0
  have hclosed : IsClosed (Set.range (kernelForm a b)) := by
    rw [Set.range_eq_univ.mpr honto]
    exact isClosed_univ
  refine ⟨lower_of_closed_range _ hinj hclosed, ?_, ⟨β, hβ, hb⟩⟩
  intro w hw
  obtain ⟨v, hv⟩ := honto (InnerProductSpace.toDual ℝ K w)
  have hz := hw v
  rw [hv, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hz
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)

-- Bound the residual on the kernel and again on the full trial space using the same norm law.
private theorem residual_norm_le (a : V →L[ℝ] V →L[ℝ] ℝ) (f : V →L[ℝ] ℝ) (u : V) :
    ‖f - a u‖ ≤ ‖f‖ + ‖a‖ * ‖u‖ :=
  (norm_sub_le f (a u)).trans (add_le_add_left (a.le_opNorm u) _)

private theorem solve_with_estimates
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ v : LinearMap.ker b.toLinearMap, α * ‖v‖ ≤ ‖kernelForm a b v‖)
    (hn : IsNondegenerate (kernelForm a b)) (hb : ∀ p, β * ‖p‖ ≤ ‖b.flip p‖)
    (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) :
    ∃ u p, IsSolution a b f g u p ∧
      ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖p‖ ≤ β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  let K := LinearMap.ker b.toLinearMap
  haveI : CompleteSpace K := b.isClosed_ker.completeSpace_coe
  obtain ⟨ug, hg, hug⟩ := lift_constraint b hβ hb g
  let F : K →L[ℝ] ℝ := (f - a ug).domRestrict K
  have hF : ‖F‖ ≤ ‖f‖ + ‖a‖ * ‖ug‖ := by
    apply (ContinuousLinearMap.opNorm_le_iff (by positivity)).mpr
    intro w
    calc
      ‖F w‖ ≤ ‖f - a ug‖ * ‖w‖ := (f - a ug).le_opNorm (w : V)
      _ ≤ _ := mul_le_mul_of_nonneg_right (residual_norm_le a f ug) (norm_nonneg w)
  obtain ⟨x, hx, hnx⟩ := exists_apply_eq_and_norm_le hα ha hn F
  let u := ug + (x : V)
  have hbzero : b (x : V) = 0 := x.property
  have hu : b u = g := by dsimp [u]; rw [map_add, hg, hbzero, add_zero]
  have hres (w : K) : (f - a u) (w : V) = 0 := by
    have h := hx w
    change a (x : V) (w : V) = f (w : V) - a ug (w : V) at h
    simp only [u, map_add, sub_apply, add_apply]
    linarith
  obtain ⟨p, hp, hnp⟩ := multiplier_of_annihilates b hβ hb (f - a u) hres
  have hu_bound : ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ := calc
    ‖u‖ ≤ ‖ug‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ‖ug‖ + α⁻¹ * (‖f‖ + ‖a‖ * ‖ug‖) :=
      add_le_add_left (hnx.trans (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hα.le))) _
    _ = α⁻¹ * ‖f‖ + (1 + ‖a‖ / α) * ‖ug‖ := by simp only [div_eq_mul_inv]; ring
    _ ≤ α⁻¹ * ‖f‖ + (1 + ‖a‖ / α) * (β⁻¹ * ‖g‖) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hug (by positivity)) _
    _ = _ := by ring
  refine ⟨u, p, ⟨fun w => ?_, fun q => DFunLike.congr_fun hu q⟩, hu_bound, ?_⟩
  · have hw := DFunLike.congr_fun hp w
    simp only [flip_apply, sub_apply] at hw
    linarith
  · calc
      ‖p‖ ≤ β⁻¹ * ‖f - a u‖ := hnp
      _ ≤ β⁻¹ * (‖f‖ + ‖a‖ *
          (α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖)) :=
        mul_le_mul_of_nonneg_left ((residual_norm_le a f u).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left hu_bound (norm_nonneg _)) _))
          (inv_nonneg.mpr hβ.le)
      _ = _ := by field_simp [hα.ne', hβ.ne'] <;> ring

/-- **Babuška–Brezzi theorem for saddle-point problems.** Let `V` and `Q` be real Hilbert spaces,
and let `a` and `b` be bounded bilinear forms on `V × V` and `V × Q`. Define the constraint kernel
`K = {v ∈ V | b v q = 0 for every q ∈ Q}`. The equations `a u w + b w p = f w` for all `w ∈ V`
and `b u q = g q` for all `q ∈ Q` have a unique solution `(u, p)` for every pair of continuous
linear functionals `f` and `g` if and only if the following conditions hold:

* There is `α > 0` such that `α ‖v‖ ≤ ‖w ↦ a v w‖` for all `v ∈ K`, with `w` ranging over `K`.
  This bounds the **first** kernel argument. Right nondegeneracy separately requires that
  `w ∈ K` with `a v w = 0` for every `v ∈ K` must be zero.
* There is `β > 0` such that `β ‖p‖ ≤ ‖v ↦ b v p‖` for all `p ∈ Q`, with `v` ranging over `V`.
  This bounds the multiplier, not the trial vector.

Each dual norm is the supremum of the absolute value on the closed unit ball of its indicated
domain. The formulation also covers zero spaces. For any positive constants `α` and `β` satisfying
the two lower bounds, and assuming right nondegeneracy, the unique solution satisfies
`‖u‖ ≤ α⁻¹ ‖f‖ + β⁻¹ (1 + ‖a‖ / α) ‖g‖` and
`‖p‖ ≤ β⁻¹ (1 + ‖a‖ / α) ‖f‖ + (‖a‖ / β²) (1 + ‖a‖ / α) ‖g‖`,
where `‖a‖` is the operator norm of the curried form.

See Guermond, *Math 661: Well-posedness and saddle point problems*, Theorems 30.1–30.2,
conditions (30.5)–(30.6), and estimates (30.7), specialized to Hilbert spaces. -/
theorem wellPosed_iff_and_estimates
    {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    ((∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ∃! z : V × Q, IsSolution a b f g z.1 z.2) ↔
      IsInfSup (kernelForm a b) ∧ IsNondegenerate (kernelForm a b) ∧ IsInfSup b.flip) ∧
    ∀ (α β : ℝ), 0 < α → 0 < β →
      (∀ v : LinearMap.ker b.toLinearMap, α * ‖v‖ ≤ ‖kernelForm a b v‖) →
      IsNondegenerate (kernelForm a b) → (∀ p : Q, β * ‖p‖ ≤ ‖b.flip p‖) →
      ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ∃ u p, IsSolution a b f g u p ∧
          ‖u‖ ≤ α⁻¹ * ‖f‖ + β⁻¹ * (1 + ‖a‖ / α) * ‖g‖ ∧
          ‖p‖ ≤ β⁻¹ * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  constructor
  · constructor
    · exact conditions_of_well_posed a b
    · rintro ⟨⟨α, hα, ha⟩, hn, ⟨β, hβ, hb⟩⟩ f g
      obtain ⟨u, p, hs, _, _⟩ := solve_with_estimates a b hα hβ ha hn hb f g
      refine ⟨(u, p), hs, ?_⟩
      rintro ⟨v, q⟩ hv
      exact eq_of_isSolution hα hβ ha hb hv hs
  · intro α β hα hβ ha hn hb f g
    exact solve_with_estimates a b hα hβ ha hn hb f g

end MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
