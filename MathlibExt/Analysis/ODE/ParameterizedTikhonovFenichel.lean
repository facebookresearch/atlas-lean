/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ComplementaryFrames
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Parameterized Tikhonov–Fenichel reduction

We start with the local factorization `h₀(x) = P(x) μ(x)` and the slow-time equation of
Feliu, Kruff and Walcher, Proposition 1. The object of Theorem 1 is to express **this reduced
system** in the coordinates of a regular parameterization `Φ`. Stability of the fast eigenvalues
is needed for the singular perturbation limit, not for this change of coordinates. We do not
assert a convergence theorem for the original family.

Matrices are continuous linear maps on finite-dimensional real normed spaces; multiplication is
composition. All hypotheses are local. In particular a solution is lifted only near its initial
time, not past the parameter chart. Inversion is Mathlib's totalized inverse (zero off the
invertible locus); each inverse used for a reduction is proved to be on the invertible locus.
-/

@[expose] public section

namespace TikhonovFenichel

open ContinuousLinearMap Filter Function Set
open scoped Topology ContDiff

variable {S F E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For fast directions `P(x) : F → E` and constraints `μ : E → F` in real normed spaces, the
slow projection at `x` is the expression `I − P(x) (Dμ(x) P(x))⁻¹ Dμ(x)`. The inverse is zero
if singular; the projection interpretation requires an invertible middle block.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, equation (5), doi:10.1007/s00332-020-09610-3. -/
noncomputable def slowProjection (P : E → F →L[ℝ] E) (μ : E → F) (x : E) : E →L[ℝ] E :=
  .id ℝ E - P x ∘L (fderiv ℝ μ x ∘L P x).inverse ∘L fderiv ℝ μ x

/-- For a real parameterization `Φ : S → E` and fast directions `P(x) : F → E`, `R(v)` takes the
first component in the inverse block `(DΦ(v) | P(Φ(v)))⁻¹`; it is zero for a singular block.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Theorem 1(c), doi:10.1007/s00332-020-09610-3. -/
noncomputable def coordinateMap (Φ : S → E) (P : E → F →L[ℝ] E) (v : S) : E →L[ℝ] S :=
  fst ℝ S F ∘L ((fderiv ℝ Φ v).coprod (P (Φ v))).inverse

/-- The local regularity hypotheses at `v : S` are: `dim E = dim S + dim F`; `Φ` is smooth at
`v`, `P` and `μ` are smooth at `x = Φ(v)`; `μ ∘ Φ` vanishes near `v`; `DΦ(v)` and `P(x)`
are injective; `Dμ(x)` is surjective; and the kernel and image of the fast Jacobian
`D(y ↦ P(y) μ(y))(x)` are complementary. The dimensions are real finranks. No sign condition
on the fast eigenvalues enters this definition of regularity for the projected equation.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Proposition 1, Remark 1 and (7), doi:10.1007/s00332-020-09610-3. -/
def RegularAt (Φ : S → E) (P : E → F →L[ℝ] E) (μ : E → F) (v : S) : Prop :=
  Module.finrank ℝ E = Module.finrank ℝ S + Module.finrank ℝ F ∧
  ContDiffAt ℝ ∞ Φ v ∧ ContDiffAt ℝ ∞ P (Φ v) ∧ ContDiffAt ℝ ∞ μ (Φ v) ∧
  μ ∘ Φ =ᶠ[𝓝 v] 0 ∧ Injective (fderiv ℝ Φ v) ∧ Injective (P (Φ v)) ∧
  Surjective (fderiv ℝ μ (Φ v)) ∧
  let J := fderiv ℝ (fun x => P x (μ x)) (Φ v)
  IsCompl J.ker J.range

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
  {Φ : S → E} {P : E → F →L[ℝ] E} {μ : E → F} {v : S}

private theorem frame_facts (h : RegularAt Φ P μ v) :
    let D := fderiv ℝ Φ v
    let B := fderiv ℝ μ (Φ v)
    let p := P (Φ v)
    let J := fderiv ℝ (fun x => P x (μ x)) (Φ v)
    J = p ∘L B ∧ J.range = p.range ∧ J.ker = D.range ∧ B ∘L D = 0 ∧
      (D.coprod p).IsInvertible ∧ (B ∘L p).IsInvertible := by
  rcases h with ⟨hdim, hΦ, hP, hμ, hz, hD, hp, hB, hc⟩
  let D := fderiv ℝ Φ v
  let B := fderiv ℝ μ (Φ v)
  let p := P (Φ v)
  let J := fderiv ℝ (fun x => P x (μ x)) (Φ v)
  have hΦ' := hΦ.differentiableAt (by simp)
  have hμ' := hμ.differentiableAt (by simp)
  have hz₀ : μ (Φ v) = 0 := hz.eq_of_nhds
  have hJ : J = p ∘L B := by
    simp [J, p, B, fderiv_clm_apply (hP.differentiableAt (by simp)) hμ', hz₀]
  have hjr : J.range = p.range := by
    rw [hJ]; exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hB)
  have hjk : J.ker = B.ker := by
    rw [hJ]; exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hp)
  have hBD : B ∘L D = 0 := (hμ'.hasFDerivAt.comp v hΦ'.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : F) v).congr_of_eventuallyEq hz)
  have ht : D.range = B.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨s, rfl⟩
      exact DFunLike.congr_fun hBD s
    · have h₁ := D.toLinearMap.finrank_range_add_finrank_ker
      have h₂ := B.toLinearMap.finrank_range_add_finrank_ker
      rw [show D.toLinearMap.ker = ⊥ from LinearMap.ker_eq_bot.mpr hD] at h₁
      rw [show B.toLinearMap.range = ⊤ from LinearMap.range_eq_top.mpr hB] at h₂
      simp only [finrank_bot, finrank_top, add_zero] at h₁ h₂
      change Module.finrank ℝ D.toLinearMap.range = Module.finrank ℝ B.toLinearMap.ker
      omega
  have hc' : IsCompl D.range p.range := by
    change IsCompl J.ker J.range at hc
    rwa [hjk, ← ht, hjr] at hc
  have hblk := isInvertible_coprod_of_isCompl hD hp hc'
  have hrev := isInvertible_coprod_of_isCompl hp hD hc'.symm
  exact ⟨hJ, hjr, hjk.trans ht.symm, hBD, hblk,
    (inverse_comp_annihilator_of_coprod hrev B hB hBD).1⟩

/-- **Parameterized Tikhonov–Fenichel reduction formula.** In finite-dimensional real normed
spaces with `dim E = dim S + dim F`, let `Φ` be smooth at `v`, `P, μ` smooth at `x = Φ(v)`, and
`μ ∘ Φ = 0` near `v`. Suppose `D = DΦ(v)` and `p = P(x)` are injective, `B = Dμ(x)` surjective,
and `J = D(P μ)(x)` has complementary kernel and image. Then `(D | p)` and `B p` are invertible,
`Q = I − p (B p)⁻¹ B` has image `ker J` and kernel `im J`, and `R` is the unique factor with
`D R = Q`. Equivalently `R D = I` and `R p = 0`. The first inverse block row `R` varies smoothly
at `v`. For every surjection `L : E → S` with `L J = 0`, `L D` is invertible and `R = (L D)⁻¹ L`.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Remark 1(c) and Theorem 1(a,c,d), doi:10.1007/s00332-020-09610-3. -/
theorem parameterizedReductionFormula (h : RegularAt Φ P μ v) :
    let D := fderiv ℝ Φ v
    let p := P (Φ v)
    let B := fderiv ℝ μ (Φ v)
    let J := fderiv ℝ (fun x => P x (μ x)) (Φ v)
    let Q := slowProjection P μ (Φ v)
    let R := coordinateMap Φ P v
    (D.coprod p).IsInvertible ∧ (B ∘L p).IsInvertible ∧ Q.range = J.ker ∧ Q.ker = J.range ∧
      D ∘L R = Q ∧ (∀ T : E →L[ℝ] S, D ∘L T = Q ↔ T = R) ∧
      (∀ T : E →L[ℝ] S, T = R ↔ T ∘L D = .id ℝ S ∧ T ∘L p = 0) ∧
      ContDiffAt ℝ ∞ (coordinateMap Φ P) v ∧
      ∀ L : E →L[ℝ] S, Surjective L → L ∘L J = 0 →
        (L ∘L D).IsInvertible ∧ R = (L ∘L D).inverse ∘L L := by
  let D := fderiv ℝ Φ v
  let p := P (Φ v)
  let B := fderiv ℝ μ (Φ v)
  let R := coordinateMap Φ P v
  let Q := slowProjection P μ (Φ v)
  obtain ⟨_, hjr, hjk, hBD, hk, ha⟩ := frame_facts h
  obtain ⟨_, hΦ, hP, _, _, hinj, _, _, _⟩ := h
  have hchar := eq_fst_comp_inverse_coprod_iff hk
  have hfirst : R ∘L D = .id ℝ S ∧ R ∘L p = 0 := (hchar R).mp rfl
  have hQR : D ∘L R = Q := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨⟨s, f⟩, rfl⟩ := hk.surjective x
    change D (R (D s + p f)) = D s + p f - p ((B ∘L p).inverse (B (D s + p f)))
    rw [map_add, show R (D s) = s from DFunLike.congr_fun hfirst.1 s,
      show R (p f) = 0 from DFunLike.congr_fun hfirst.2 f, add_zero, map_add,
      show B (D s) = 0 from DFunLike.congr_fun hBD s, zero_add,
      show (B ∘L p).inverse (B (p f)) = f from ha.inverse_apply_self f, add_sub_cancel_right]
  have hr : Surjective R := fun s => ⟨D s, DFunLike.congr_fun hfirst.1 s⟩
  refine ⟨hk, ha, ?_, ?_, hQR, ?_, hchar, ?_, ?_⟩
  · rw [hjk]
    change Q.range = D.range
    rw [← hQR]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hr)
  · rw [hjr]
    change Q.ker = p.range
    rw [← hQR]
    ext x
    obtain ⟨⟨s, f⟩, rfl⟩ := hk.surjective x
    change D (R (D s + p f)) = 0 ↔ D s + p f ∈ p.range
    rw [map_add, show R (D s) = s from DFunLike.congr_fun hfirst.1 s,
      show R (p f) = 0 from DFunLike.congr_fun hfirst.2 f, add_zero]
    constructor
    · intro hs
      refine ⟨f, ?_⟩
      change p f = D s + p f
      rw [hs, zero_add]
    · rintro ⟨g, hg⟩
      change p g = D s + p f at hg
      have ht := congrArg R hg
      rw [map_add, show R (D s) = s from DFunLike.congr_fun hfirst.1 s,
        show R (p f) = 0 from DFunLike.congr_fun hfirst.2 f,
        show R (p g) = 0 from DFunLike.congr_fun hfirst.2 g, add_zero] at ht
      rw [← ht, map_zero]
  · intro T
    change D ∘L T = Q ↔ T = R
    rw [← hQR]
    exact ⟨fun he => ContinuousLinearMap.ext fun x => hinj (DFunLike.congr_fun he x),
      fun he => he ▸ rfl⟩
  · have hd : ContDiffAt ℝ ∞ (fderiv ℝ Φ) v := hΦ.fderiv_right (by simp)
    let C := fun w => (fderiv ℝ Φ w).coprod (P (Φ w))
    have hb : ContDiffAt ℝ ∞ C v :=
      (hd.clm_comp (contDiffAt_const (c := fst ℝ S F))).add
        ((hP.comp v hΦ).clm_comp (contDiffAt_const (c := snd ℝ S F)))
    exact (contDiffAt_const (c := fst ℝ S F)).clm_comp
      (ContDiffAt.comp (f := C) v hk.contDiffAt_map_inverse hb)
  · intro L hL hLJ
    have hLP : L ∘L p = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      obtain ⟨x, hx⟩ := hjr.ge (show p f ∈ p.range from ⟨f, rfl⟩)
      change L (p f) = 0
      rw [← hx]; exact DFunLike.congr_fun hLJ x
    obtain ⟨hi, he⟩ := inverse_comp_annihilator_of_coprod hk L hL hLP
    exact ⟨hi, he.symm⟩

/-- **Reduced equation from a left annihilator.** Let the finite-dimensional real spaces have
`dim E = dim S + dim F`. At `v = γ(t)`, suppose `Φ,P,μ` are smooth at their respective points,
`μ ∘ Φ` is locally zero, `DΦ(v)` and `P(x)` are injective and `Dμ(x)` is surjective at `x = Φ(v)`,
and `J = D(P μ)(x)` has complementary kernel and image. Given any surjection `L : E → S` with
`L J = 0`, a parameter curve with velocity `u` lifts at `t` to the ambient velocity `Q(x) h₁(x)`
if and only if `u = (L DΦ(v))⁻¹ L h₁(x)`. The annihilator need not be smooth.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Theorem 1(b,d), equations (8)–(10), doi:10.1007/s00332-020-09610-3. -/
theorem hasDerivAt_projected_iff {γ : ℝ → S} {t : ℝ} {u : S} (hγ : HasDerivAt γ u t)
    (h : RegularAt Φ P μ (γ t)) (L : E →L[ℝ] S) (hL : Surjective L)
    (hLJ : L ∘L fderiv ℝ (fun x => P x (μ x)) (Φ (γ t)) = 0) (h₁ : E → E) :
    HasDerivAt (Φ ∘ γ) (slowProjection P μ (Φ (γ t)) (h₁ (Φ (γ t)))) t ↔
      u = (L ∘L fderiv ℝ Φ (γ t)).inverse (L (h₁ (Φ (γ t)))) := by
  obtain ⟨_, _, _, _, hQR, _, _, _, hform⟩ := parameterizedReductionFormula h
  have hR := (hform L hL hLJ).2
  have hc := (h.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  have hf := DFunLike.congr_fun hQR (h₁ (Φ (γ t)))
  rw [hR] at hf
  change fderiv ℝ Φ (γ t) ((L ∘L fderiv ℝ Φ (γ t)).inverse (L (h₁ (Φ (γ t))))) = _ at hf
  constructor
  · intro ha
    exact h.2.2.2.2.2.1 ((hc.unique ha).trans hf.symm)
  · intro hu
    rwa [hu, hf] at hc

/-- **Local solutions in parameter coordinates.** Let the finite-dimensional real parameter, fast
and state spaces satisfy `dim E = dim S + dim F`. Near `v`, assume `Φ, P, μ` are smooth at the
respective points, `μ ∘ Φ` vanishes locally, `DΦ` and `P` are injective, `Dμ` is onto, and the
fast Jacobian has complementary kernel and image (`RegularAt`). If `h₁` is smooth at `Φ(v)` and
`x` solves `x' = Q(x) h₁(x)` near `t₀` with `x(t₀) = Φ(v)`, there exists a curve `γ` starting
at `v` solving `γ' = R(γ) h₁(Φ(γ))` near `t₀`, with `x = Φ ∘ γ` on a neighborhood of `t₀`.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, equations (6)–(9) and Theorem 1(b), doi:10.1007/s00332-020-09610-3. -/
theorem exists_parameterizedSolution (hreg : ∀ᶠ w in 𝓝 v, RegularAt Φ P μ w)
    {h₁ : E → E} (hh₁ : ContDiffAt ℝ ∞ h₁ (Φ v)) {x : ℝ → E} {t₀ : ℝ}
    (hx₀ : x t₀ = Φ v) (hx : IsIntegralCurveAt x (fun _ y => slowProjection P μ y (h₁ y)) t₀) :
    ∃ γ : ℝ → S, γ t₀ = v ∧
      IsIntegralCurveAt γ (fun _ w => coordinateMap Φ P w (h₁ (Φ w))) t₀ ∧
      x =ᶠ[𝓝 t₀] Φ ∘ γ := by
  let V := fun y => slowProjection P μ y (h₁ y)
  let U := fun w => coordinateMap Φ P w (h₁ (Φ w))
  have h := hreg.self_of_nhds
  obtain ⟨_, _, _, _, _, _, _, hR, _⟩ := parameterizedReductionFormula h
  obtain ⟨_, _, _, _, _, ha⟩ := frame_facts h
  obtain ⟨_, hΦ, hP, hμ, _⟩ := h
  have hU : ContDiffAt ℝ 1 U v := (hR.clm_apply (hh₁.comp v hΦ)).of_le (by simp)
  have hb : ContDiffAt ℝ ∞ (fderiv ℝ μ) (Φ v) := hμ.fderiv_right (by simp)
  let A := fun y => fderiv ℝ μ y ∘L P y
  have hi : ContDiffAt ℝ ∞ (fun y => (A y).inverse) (Φ v) :=
    ContDiffAt.comp (f := A) (Φ v) ha.contDiffAt_map_inverse (hb.clm_comp hP)
  have hQ : ContDiffAt ℝ ∞ (slowProjection P μ) (Φ v) :=
    (contDiffAt_const (c := ContinuousLinearMap.id ℝ E)).sub (hP.clm_comp (hi.clm_comp hb))
  have hV : ContDiffAt ℝ 1 V (Φ v) := (hQ.clm_apply hh₁).of_le (by simp)
  obtain ⟨γ, hγ₀, ε, hε, hder⟩ :=
    hU.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hγ : IsIntegralCurveAt γ (fun _ => U) t₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - ε < t₀) (by linarith : t₀ < t₀ + ε)]
      with t ht using hder t ht
  have ht : Tendsto γ (𝓝 t₀) (𝓝 v) := by simpa only [hγ₀] using hγ.continuousAt.tendsto
  have hamb : IsIntegralCurveAt (Φ ∘ γ) (fun _ => V) t₀ := by
    filter_upwards [ht.eventually hreg, hγ] with t hw hd
    have hf := (parameterizedReductionFormula hw).2.2.2.2.1
    have hchain := (hw.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    have hv' : fderiv ℝ Φ (γ t) (U (γ t)) = V (Φ (γ t)) :=
      DFunLike.congr_fun hf (h₁ (Φ (γ t)))
    exact hv' ▸ hchain
  obtain ⟨K, s, hs, hLip⟩ := hV.exists_lipschitzOnWith
  have hinit : x t₀ = (Φ ∘ γ) t₀ := by simp [hx₀, hγ₀]
  have hxs : ∀ᶠ t in 𝓝 t₀, x t ∈ s := hx.continuousAt.tendsto (by simpa only [hx₀] using hs)
  have hgs : ∀ᶠ t in 𝓝 t₀, (Φ ∘ γ) t ∈ s :=
    hamb.continuousAt.tendsto (by simpa only [Function.comp_apply, hγ₀] using hs)
  exact ⟨γ, hγ₀, hγ, ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => s)
    (Eventually.of_forall fun _ => hLip) (hx.and hxs) (hamb.and hgs) hinit⟩

omit [FiniteDimensional ℝ S] in
/-- For a graph chart with tangent `(I,G)` and fast column `(P₁,P₂)` in real normed spaces with
finite-dimensional `F`, suppose their block is invertible. Then `A = G P₁ − P₂` is invertible;
the coordinate row applied to `(u,z)` is `u + P₁ A⁻¹ (z − G u)`. Thus the two
blocks are `I − P₁ A⁻¹ G` and `P₁ A⁻¹`, including the coordinate-subspace case `G = 0`.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Corollary 1 and Remark 4(c), doi:10.1007/s00332-020-09610-3. -/
theorem graph_coordinateFormula (G : S →L[ℝ] F) (P₁ : F →L[ℝ] S) (P₂ : F →L[ℝ] F)
    (h : (((ContinuousLinearMap.id ℝ S).prod G).coprod (P₁.prod P₂)).IsInvertible) :
    let A := G ∘L P₁ - P₂
    A.IsInvertible ∧ ∀ u z,
      ((((ContinuousLinearMap.id ℝ S).prod G).coprod (P₁.prod P₂)).inverse (u, z)).1 =
      u + P₁ (A.inverse (z - G u)) := by
  let A := G ∘L P₁ - P₂
  let C := ((ContinuousLinearMap.id ℝ S).prod G).coprod (P₁.prod P₂)
  have image (s : S) (f : F) : C (s, f) = (s + P₁ f, G s + P₂ f) := rfl
  have hs : Surjective A := by
    intro y
    obtain ⟨⟨s,f⟩, he⟩ := h.surjective (0, -y)
    change C (s,f) = _ at he
    rw [image] at he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change s + P₁ f = 0 at h₁
    change G s + P₂ f = -y at h₂
    have hn : s = -(P₁ f) := eq_neg_of_add_eq_zero_left h₁
    rw [hn, map_neg] at h₂
    exact ⟨f, by change G (P₁ f) - P₂ f = y; abel_nf at h₂ ⊢; grind⟩
  have hk := LinearMap.ker_eq_bot.mpr
    ((LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr hs)
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have ha : A.IsInvertible := ⟨.ofBijective A hk hr, ContinuousLinearEquiv.coe_ofBijective A hk hr⟩
  refine ⟨ha, fun u z => ?_⟩
  obtain ⟨⟨s,f⟩, he⟩ := h.surjective (u,z)
  change C (s,f) = (u,z) at he
  have hc := h.inverse_apply_self (s,f)
  change C.inverse (C (s,f)) = (s,f) at hc
  rw [he] at hc
  change (C.inverse (u,z)).1 = _
  rw [hc]
  rw [image] at he
  have hu := congrArg Prod.fst he
  have hz := congrArg Prod.snd he
  change s + P₁ f = u at hu
  change G s + P₂ f = z at hz
  have hn : z - G u = A (-f) := by rw [← hu, ← hz]; simp [A]; abel
  rw [hn, ha.inverse_apply_self, map_neg, ← hu]; simp

/-- **Conservation in parameter coordinates.** Under the finite-dimensional real regularity
hypotheses (dimension sum, smooth `Φ,P,μ`, `μ ∘ Φ = 0` locally, full ranks of `DΦ,P,Dμ`, and
complementary kernel and image of the fast Jacobian), let `ψ` be smooth at `x = Φ(v)`. Suppose
`H(0,y) = P(y) μ(y)` near `x`, `∂ε H(0,x) = h₁` from the right, and `Dψ(y) H(ε,y) = 0` for
all nearby `y` and all sufficiently small nonnegative `ε` there. Then `D(ψ ∘ Φ)(v) R(v) h₁ = 0`,
the pointwise directional-derivative criterion for a first integral of the reduced system.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Proposition 2, doi:10.1007/s00332-020-09610-3. -/
theorem firstIntegral_pullback (h : RegularAt Φ P μ v) {ψ : E → ℝ} (hψ : ContDiffAt ℝ ∞ ψ (Φ v))
    {H : ℝ → E → E} {h₁ : E} (h₀ : H 0 =ᶠ[𝓝 (Φ v)] fun y => P y (μ y))
    (hε : HasDerivWithinAt (fun ε => H ε (Φ v)) h₁ (Ici 0) 0)
    (hc : ∀ᶠ y in 𝓝 (Φ v), ∀ᶠ ε in 𝓝[Ici 0] (0 : ℝ), fderiv ℝ ψ y (H ε y) = 0) :
    fderiv ℝ (ψ ∘ Φ) v (coordinateMap Φ P v h₁) = 0 := by
  let x := Φ v
  let B := fderiv ℝ μ x
  let A := fderiv ℝ ψ x
  let J := fderiv ℝ (fun y => P y (μ y)) x
  have hψ' := hψ.differentiableAt (by simp)
  have hψ'' := (hψ.fderiv_right (m := 1) (by simp)).differentiableAt_one
  obtain ⟨_, hjr, _⟩ := frame_facts h
  have hQR := (parameterizedReductionFormula h).2.2.2.2.1
  obtain ⟨_, hΦ, hP, hμ, hz, _⟩ := h
  have hz₀ : μ x = 0 := hz.eq_of_nhds
  have hc₀ : (fun y => fderiv ℝ ψ y (P y (μ y))) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hc, h₀] with y hy he
    rw [← he]; exact hy.self_of_nhdsWithin (by simp)
  have hd := hψ''.hasFDerivAt.clm_apply
    (((hP.differentiableAt (by simp)).clm_apply (hμ.differentiableAt (by simp))).hasFDerivAt)
  have hAJ : A ∘L J = 0 := by
    simpa [x, A, J, show μ (Φ v) = 0 from hz₀] using
      hd.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hc₀)
  have hAP (f : F) : A (P x f) = 0 := by
    obtain ⟨y, hy⟩ := hjr.ge (show P x f ∈ (P x).range from ⟨f, rfl⟩)
    rw [← hy]; exact DFunLike.congr_fun hAJ y
  have he := (A.hasFDerivAt.comp_hasDerivWithinAt 0 hε).derivWithin (uniqueDiffWithinAt_Ici _)
  have he₀ : HasDerivWithinAt (fun ε => A (H ε x)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr_of_eventuallyEq_of_mem
      hc.self_of_nhds (by simp)
  have hslow : A h₁ = 0 := he.symm.trans (he₀.derivWithin (uniqueDiffWithinAt_Ici _))
  rw [fderiv_comp v hψ' (hΦ.differentiableAt (by simp))]
  change A ((fderiv ℝ Φ v ∘L coordinateMap Φ P v) h₁) = 0
  rw [hQR]
  change A (h₁ - P x ((B ∘L P x).inverse (B h₁))) = 0
  rw [map_sub, hslow, hAP, sub_zero]

/-- **Conservation along a reduced solution.** Let `T` be a convex real time interval and `γ`
solve the parameterized reduced equation on `T`, with one-sided derivatives at included endpoints.
In finite-dimensional real spaces with `dim E = dim S + dim F`, at each `v = γ(t)` assume `Φ,P,μ`
are smooth, `μ ∘ Φ` vanishes locally, `DΦ,P` are injective, `Dμ` is surjective, and the kernel
and image of the fast Jacobian are complementary. At `x = Φ(v)` assume `ψ` is smooth,
`H(0,y) = P(y) μ(y)` nearby, the right parameter derivative of `H(ε,x)` is `h₁(x)` at zero,
and `Dψ(y) H(ε,y) = 0` for nearby `y` and all sufficiently small nonnegative `ε` there.
Then `ψ(Φ(γ(t)))` has the same value at any two times in `T`.

Sources: Feliu, Kruff and Walcher, *Tikhonov–Fenichel Reduction for Parameterized Critical
Manifolds*, Proposition 2, doi:10.1007/s00332-020-09610-3. -/
theorem firstIntegral_eq_along_solution {T : Set ℝ} (hT : Convex ℝ T) {γ : ℝ → S}
    {h₁ : E → E} (hγ : IsIntegralCurveOn γ (fun _ w => coordinateMap Φ P w (h₁ (Φ w))) T)
    (hreg : ∀ t ∈ T, RegularAt Φ P μ (γ t)) {ψ : E → ℝ} {H : ℝ → E → E}
    (hψ : ∀ t ∈ T, ContDiffAt ℝ ∞ ψ (Φ (γ t)))
    (h₀ : ∀ t ∈ T, H 0 =ᶠ[𝓝 (Φ (γ t))] fun y => P y (μ y))
    (hε : ∀ t ∈ T, HasDerivWithinAt (fun ε => H ε (Φ (γ t))) (h₁ (Φ (γ t))) (Ici 0) 0)
    (hc : ∀ t ∈ T, ∀ᶠ y in 𝓝 (Φ (γ t)), ∀ᶠ ε in 𝓝[Ici 0] (0 : ℝ), fderiv ℝ ψ y (H ε y) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) : ψ (Φ (γ t₁)) = ψ (Φ (γ t₂)) := by
  have hd (t : ℝ) (ht : t ∈ T) : HasDerivWithinAt ((ψ ∘ Φ) ∘ γ) 0 T t := by
    have hz := firstIntegral_pullback (hreg t ht) (hψ t ht) (h₀ t ht) (hε t ht) (hc t ht)
    have hdiff := ((hψ t ht).comp (γ t) (hreg t ht).2.1).differentiableAt (by simp)
    have hchain := hdiff.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    rwa [hz] at hchain
  have hbound := hT.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (by simp) ht₂ ht₁
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, Function.comp_apply] using hbound

end TikhonovFenichel
