/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Cone.Basic

/-!
# Generalized probabilistic theories

For every `d : ℕ`, we model single-party state and effect spaces in `ℝ^(d+1)`
using closed, salient, generating convex cones containing zero. We characterize when a finite
set of real linear maps preserving the unit pairing extends a starting GPT with the same effect
cone: every finite word, including the empty word, must give nonnegative pairings with all
starting physical effects on all starting normalized states. Neither duality of the starting cones
nor preservation of the starting state cone by the generators is assumed.

## References

* Serge Massar, *Undecidability of consistency of generalized probabilistic theories*,
  Physical Review A **114** (2026), 042201, https://doi.org/10.1103/42zl-6wmw.
  Sections II.A–B and IV.A; equation numbers (1)–(5), (7)–(8), and (34)–(36)
  refer to arXiv:2603.07002v4.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.Foundations

open Set
open scoped RealInnerProductSpace

local notation "V[" d "]" => EuclideanSpace ℝ (Fin (d + 1))

variable {d : ℕ}

/-- **Single-party generalized probabilistic theory** (Massar, §II.A, Eqs. (1), (2), (4), (5)).
In `ℝ^(d+1)` for `d : ℕ`, both real convex cones contain zero, are closed and salient (no
nonzero vector belongs together with its negative), and span the ambient space. All cone effects
pair nonnegatively with all cone states, using the real Euclidean inner product. The unit effect
`u` is interior to the effect cone. `S` is the slice of the state cone pairing to one with `u`,
and `E` consists of the cone effects `e` such that `u - e` is also in the effect cone. The affine
dimension of `S` is `d`, and `E` spans the ambient space. -/
def IsSinglePartyGPT (u : V[d]) (CS CE : ConvexCone ℝ (V[d])) (S E : Set (V[d])) : Prop :=
  CS.Pointed ∧ IsClosed (CS : Set (V[d])) ∧ CS.Salient ∧
    Submodule.span ℝ (CS : Set (V[d])) = ⊤ ∧
  CE.Pointed ∧ IsClosed (CE : Set (V[d])) ∧ CE.Salient ∧
    Submodule.span ℝ (CE : Set (V[d])) = ⊤ ∧
  (∀ e ∈ CE, ∀ x ∈ CS, 0 ≤ ⟪e, x⟫) ∧ u ∈ interior (CE : Set (V[d])) ∧
  S = {x | x ∈ CS ∧ ⟪u, x⟫ = 1} ∧ E = {e | e ∈ CE ∧ u - e ∈ CE} ∧
  Module.finrank ℝ (affineSpan ℝ S).direction = d ∧ Submodule.span ℝ E = ⊤

variable {u : V[d]} {CS CE : ConvexCone ℝ (V[d])} {S E : Set (V[d])}

/-- **Constructing a single-party GPT from cones.** Two closed, zero-containing salient convex
cones spanning `ℝ^(d+1)`, with nonnegative cross-pairings and unit effect `u` interior to the
effect cone, give a single-party GPT when the normalized state slice has affine dimension `d`
and the effect interval spans `ℝ^(d+1)`. -/
theorem isSinglePartyGPT_of_cones
    (hs0 : CS.Pointed) (hsC : IsClosed (CS : Set (V[d]))) (hsS : CS.Salient)
    (hsG : Submodule.span ℝ (CS : Set (V[d])) = ⊤)
    (he0 : CE.Pointed) (heC : IsClosed (CE : Set (V[d]))) (heS : CE.Salient)
    (heG : Submodule.span ℝ (CE : Set (V[d])) = ⊤)
    (hpair : ∀ e ∈ CE, ∀ x ∈ CS, 0 ≤ ⟪e, x⟫)
    (hu : u ∈ interior (CE : Set (V[d])))
    (hd : Module.finrank ℝ (affineSpan ℝ {x | x ∈ CS ∧ ⟪u, x⟫ = 1}).direction = d)
    (he : Submodule.span ℝ {e | e ∈ CE ∧ u - e ∈ CE} = ⊤) :
    IsSinglePartyGPT u CS CE {x | x ∈ CS ∧ ⟪u, x⟫ = 1} {e | e ∈ CE ∧ u - e ∈ CE} :=
  ⟨hs0, hsC, hsS, hsG, he0, heC, heS, heG, hpair, hu, rfl, rfl, hd, he⟩

/-- **Effect probabilities.** In a single-party GPT the Euclidean pairing of a physical effect
and a normalized state belongs to the closed interval $[0,1]$. -/
theorem IsSinglePartyGPT.probability_mem_Icc (h : IsSinglePartyGPT u CS CE S E)
    {e x : V[d]} (he : e ∈ E) (hx : x ∈ S) : ⟪e, x⟫ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hp, _, rfl, rfl, _, _⟩ := h
  refine ⟨hp e he.1 x hx.1, ?_⟩
  simpa only [inner_sub_left, hx.2, sub_nonneg] using hp (u - e) he.2 x hx.1

/-- **Product of a transformation word** (Massar, §IV.A, Eq. (34)). For a list of real linear
endomorphisms on `ℝ^(d+1)`, apply the first map first and the last map last. The empty word
is the identity linear map. -/
def transformationProduct (w : List (V[d] →ₗ[ℝ] V[d])) : V[d] →ₗ[ℝ] V[d] :=
  w.foldl (fun P A => A.comp P) LinearMap.id

/-- **Empty product.** The transformation product of the empty list sends every vector to itself. -/
@[simp] theorem transformationProduct_nil_apply (x : V[d]) : transformationProduct [] x = x := rfl

/-- **First letter of a word.** Applying the product of a nonempty word to a vector applies the
first letter to that vector and then applies the product of the tail. -/
@[simp] theorem transformationProduct_cons_apply (A : V[d] →ₗ[ℝ] V[d])
    (w : List (V[d] →ₗ[ℝ] V[d])) (x : V[d]) :
    transformationProduct (A :: w) x = transformationProduct w (A x) := by
  have fold_apply (P : V[d] →ₗ[ℝ] V[d]) (y : V[d]) :
      (w.foldl (fun Q B => B.comp Q) P) y = w.foldl (fun z B => B z) (P y) :=
    (List.foldl_hom (fun Q : V[d] →ₗ[ℝ] V[d] => Q y) (fun _ _ => rfl)).symm
  simp only [transformationProduct, List.foldl_cons, fold_apply, LinearMap.comp_apply,
    LinearMap.id_apply]

/-- **Generated transformations** (Massar, §IV.A, Eq. (34)). The products of all finite lists
whose letters belong to `T`, including the identity even if `T` is empty. -/
def generatedTransformations (T : Finset (V[d] →ₗ[ℝ] V[d])) : Set (V[d] →ₗ[ℝ] V[d]) :=
  {P | ∃ w : List (V[d] →ₗ[ℝ] V[d]), (∀ A ∈ w, A ∈ T) ∧ transformationProduct w = P}

/-- **Generated state space** (Massar, §IV.A, Eq. (35)). The closed convex hull of the images
of starting vectors in `S` under every product of generators in `T`, including the identity. -/
def generatedStateSpace (S : Set (V[d])) (T : Finset (V[d] →ₗ[ℝ] V[d])) : Set (V[d]) :=
  closedConvexHull ℝ {x | ∃ ω ∈ S, ∃ P ∈ generatedTransformations T, P ω = x}

/-- **Word images belong to the generated state space.** If every letter of `w` belongs to `T`,
the product of `w` sends each vector of `S` into the generated state space. -/
theorem transformationProduct_mem_generatedStateSpace {T : Finset (V[d] →ₗ[ℝ] V[d])}
    {w : List (V[d] →ₗ[ℝ] V[d])} (hw : ∀ A ∈ w, A ∈ T) {ω : V[d]} (hω : ω ∈ S) :
    transformationProduct w ω ∈ generatedStateSpace S T :=
  subset_closedConvexHull ⟨ω, hω, _, ⟨w, hw, rfl⟩, rfl⟩

/-- **State generation without generators.** With an empty generating set the generated state
space is exactly the closed convex hull of the starting set. -/
@[simp] theorem generatedStateSpace_empty (S : Set (V[d])) :
    generatedStateSpace S ∅ = closedConvexHull ℝ S := by
  unfold generatedStateSpace
  congr 1
  ext x
  constructor
  · rintro ⟨ω, hω, _, ⟨w, hw, rfl⟩, rfl⟩
    cases w with
    | nil => simpa using hω
    | cons A w => exact (Finset.notMem_empty A (hw A (List.mem_cons_self ..))).elim
  · intro hx
    exact ⟨x, hx, LinearMap.id, ⟨[], by simp, rfl⟩, rfl⟩

/-- **Consistency of candidate transformations with a starting GPT** (Massar, §II.B, Eq. (8),
and §IV.A, Eqs. (34)–(35)). The starting cones and slices form a single-party GPT; each member
of the finite set `T` preserves the pairing with `u` on the whole ambient space; and some state
cone, with the same effect cone and effect interval, makes the generated state space a
single-party GPT. The generators need not preserve the starting state cone. -/
def IsConsistentGPTTransformations (u : V[d]) (CS CE : ConvexCone ℝ (V[d]))
    (S E : Set (V[d])) (T : Finset (V[d] →ₗ[ℝ] V[d])) : Prop :=
  IsSinglePartyGPT u CS CE S E ∧ (∀ A ∈ T, ∀ x, ⟪u, A x⟫ = ⟪u, x⟫) ∧
    ∃ C : ConvexCone ℝ (V[d]), IsSinglePartyGPT u C CE (generatedStateSpace S T) E

/-- **Consistency of the generating set alone** (Massar, §IV.A, after Eq. (36)). For a fixed
unit effect `u` in `ℝ^(d+1)`, there exist starting state and effect cones and slices for which
the finite set `T` of real linear maps is consistent. -/
def HasConsistentGPTRealization (u : V[d]) (T : Finset (V[d] →ₗ[ℝ] V[d])) : Prop :=
  ∃ (CS CE : ConvexCone ℝ (V[d])) (S E : Set (V[d])), IsConsistentGPTTransformations u CS CE S E T

/-- **A witness for consistency of the generating set.** A compatible starting GPT exhibits
consistency of its finite generating set at that unit effect. -/
theorem IsConsistentGPTTransformations.hasConsistentGPTRealization {T : Finset (V[d] →ₗ[ℝ] V[d])}
    (h : IsConsistentGPTTransformations u CS CE S E T) : HasConsistentGPTRealization u T :=
  ⟨CS, CE, S, E, h⟩

private theorem exists_pos_sub_smul_mem {K : Set (V[d])} (hu : u ∈ interior K) (x : V[d]) :
    ∃ r : ℝ, 0 < r ∧ u - r • x ∈ K := by
  have hc : ContinuousAt (fun r : ℝ => u - r • x) 0 := by fun_prop
  have hn : ∀ᶠ r : ℝ in nhds 0, u - r • x ∈ K :=
    hc.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hu))
  have hn' : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), u - r • x ∈ K :=
    hn.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r ∈ Ioi 0 := self_mem_nhdsWithin
  exact (hpos.and hn').exists

private theorem inner_pos_of_mem_of_ne_zero (hu : u ∈ interior (CE : Set (V[d]))) {x : V[d]}
    (hx : x ≠ 0) (hp : ∀ e ∈ CE, 0 ≤ ⟪e, x⟫) : 0 < ⟪u, x⟫ := by
  obtain ⟨r, hr, he⟩ := exists_pos_sub_smul_mem hu x
  have h := hp _ he
  rw [inner_sub_left, real_inner_smul_left] at h
  have hxx : 0 < ⟪x, x⟫ := real_inner_self_pos.mpr hx
  linarith [mul_pos hr hxx]

private theorem word_preserves_normalization {T : Finset (V[d] →ₗ[ℝ] V[d])}
    (h : ∀ A ∈ T, ∀ x, ⟪u, A x⟫ = ⟪u, x⟫)
    (w : List (V[d] →ₗ[ℝ] V[d])) (hw : ∀ A ∈ w, A ∈ T) (x : V[d]) :
    ⟪u, transformationProduct w x⟫ = ⟪u, x⟫ := by
  induction w generalizing x with
  | nil => simp
  | cons A w ih =>
    rw [transformationProduct_cons_apply, ih (fun B hB => hw B (List.mem_cons_of_mem _ hB)),
      h A (hw A (List.mem_cons_self ..))]

private theorem closure_cone_hull_slice {K : Set (V[d])} (hKc : Convex ℝ K) (hKcl : IsClosed K)
    (hK : ∀ x ∈ K, ⟪u, x⟫ = 1) :
    {x | x ∈ (ConvexCone.hull ℝ K).closure ∧ ⟪u, x⟫ = 1} = K := by
  refine subset_antisymm (fun x hx => ?_) (fun x hx => ⟨subset_closure
    (ConvexCone.subset_hull hx), hK x hx⟩)
  obtain ⟨hxc, hxu⟩ := hx
  let n : V[d] → V[d] := fun y => ⟪u, y⟫⁻¹ • y
  have hinner : Continuous (fun y : V[d] => ⟪u, y⟫) := continuous_const.inner continuous_id
  have hne : ⟪u, x⟫ ≠ 0 := hxu.trans_ne one_ne_zero
  have hn : ContinuousAt n x := (hinner.continuousAt.inv₀ hne).smul continuousAt_id
  have hsub : n '' ((ConvexCone.hull ℝ K : ConvexCone ℝ (V[d])) : Set (V[d])) ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := (ConvexCone.mem_hull_of_convex hKc).mp hy
    simpa [n, real_inner_smul_right, hK z hz, smul_smul, inv_mul_cancel₀ hr.ne'] using hz
  have := closure_minimal hsub hKcl (mem_closure_image hn hxc)
  simpa [n, hxu] using this

private theorem direction_le_normalization_ker {K : Set (V[d])} (hK : ∀ x ∈ K, ⟪u, x⟫ = 1) :
    (affineSpan ℝ K).direction ≤ LinearMap.ker (innerₗ (V[d]) u) := by
  rw [direction_affineSpan, vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp [inner_sub_right, hK _ hx, hK _ hy]

/-- **All-word consistency criterion** (Massar, §IV.A, Eq. (36)). A finite set of real linear maps
is consistent with the specified starting GPT exactly when the starting cones and slices form a
single-party GPT, every generator preserves the unit pairing everywhere, and the pairing
$\langle e,T_w\omega\rangle$ is nonnegative for every starting physical effect $e$, starting
normalized state $\omega$, and finite word $w$ of generators. The empty word is included; neither
rationality, a length bound, nor invariance of the starting states is assumed. -/
theorem isConsistentGPTTransformations_iff {T : Finset (V[d] →ₗ[ℝ] V[d])} :
    IsConsistentGPTTransformations u CS CE S E T ↔
      IsSinglePartyGPT u CS CE S E ∧ (∀ A ∈ T, ∀ x, ⟪u, A x⟫ = ⟪u, x⟫) ∧
        ∀ e ∈ E, ∀ ω ∈ S, ∀ w : List (V[d] →ₗ[ℝ] V[d]),
          (∀ A ∈ w, A ∈ T) → 0 ≤ ⟪e, transformationProduct w ω⟫ := by
  constructor
  · rintro ⟨hS, hnorm, C, hC⟩
    exact ⟨hS, hnorm, fun e he ω hω w hw =>
      (hC.probability_mem_Icc he (transformationProduct_mem_generatedStateSpace hw hω)).1⟩
  · rintro ⟨hS, hnorm, hwords⟩
    refine ⟨hS, hnorm, ?_⟩
    obtain ⟨_, _, _, hsG, he0, heC, heS, heG, hp, hu, hSdef, hE, hd, heSpan⟩ := hS
    let K := generatedStateSpace S T
    let C := (ConvexCone.hull ℝ K).closure
    have hKc : Convex ℝ K := convex_closedConvexHull
    have hKcl : IsClosed K := isClosed_closedConvexHull
    have hKC : K ⊆ (C : Set (V[d])) := fun _ hx => subset_closure (ConvexCone.subset_hull hx)
    have hSK : S ⊆ K := by
      intro ω hω
      simpa using transformationProduct_mem_generatedStateSpace (T := T) (w := []) (by simp) hω
    have hSnorm (x : V[d]) (hx : x ∈ S) : ⟪u, x⟫ = 1 := (hSdef ▸ hx).2
    have hKnorm : ∀ x ∈ K, ⟪u, x⟫ = 1 := by
      apply closedConvexHull_min (t := {x | ⟪u, x⟫ = 1})
      · rintro _ ⟨ω, hω, _, ⟨w, hw, rfl⟩, rfl⟩
        exact (word_preserves_normalization hnorm w hw ω).trans (hSnorm ω hω)
      · exact (convex_singleton (1 : ℝ)).linear_preimage (innerₗ (V[d]) u)
      · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hKpair : ∀ e ∈ E, ∀ x ∈ K, 0 ≤ ⟪e, x⟫ := by
      intro e he
      apply closedConvexHull_min (t := {x | 0 ≤ ⟪e, x⟫})
      · rintro _ ⟨ω, hω, _, ⟨w, hw, rfl⟩, rfl⟩
        exact hwords e he ω hω w hw
      · exact (convex_Ici (0 : ℝ)).linear_preimage (innerₗ (V[d]) e)
      · exact isClosed_le continuous_const (continuous_const.inner continuous_id)
    have hpair : ∀ e ∈ CE, ∀ x ∈ C, 0 ≤ ⟪e, x⟫ := by
      intro e he
      obtain ⟨r, hr, hre⟩ := exists_pos_sub_smul_mem hu e
      have he' : r • e ∈ E := hE.symm ▸ ⟨CE.smul_mem hr he, hre⟩
      refine closure_minimal (t := {x : V[d] | 0 ≤ ⟪e, x⟫}) ?_
        (isClosed_le continuous_const (continuous_const.inner continuous_id))
      intro x hx
      obtain ⟨a, ha, y, hy, rfl⟩ := (ConvexCone.mem_hull_of_convex hKc).mp hx
      have hp' := hKpair (r • e) he' y hy
      rw [real_inner_smul_left] at hp'
      change 0 ≤ ⟪e, a • y⟫
      rw [real_inner_smul_right]
      exact mul_nonneg ha.le (nonneg_of_mul_nonneg_right hp' hr)
    have hCcl : IsClosed (C : Set (V[d])) := isClosed_closure
    have hSnonzero : ∃ x ∈ CS, x ≠ (0 : V[d]) := by
      by_contra! h
      have hs : Submodule.span ℝ (CS : Set (V[d])) ≤ ⊥ := Submodule.span_le.mpr fun x hx =>
        (Submodule.mem_bot ℝ).mpr (h x hx)
      exact not_le_of_gt bot_lt_top (hsG ▸ hs)
    have hnormalize (x : V[d]) (hx : x ∈ CS) (hx0 : x ≠ 0) :
        ⟪u, x⟫⁻¹ • x ∈ S := by
      have hpos := inner_pos_of_mem_of_ne_zero hu hx0 (fun e he => hp e he x hx)
      refine hSdef.symm ▸ ⟨CS.smul_mem (inv_pos.mpr hpos) hx, ?_⟩
      rw [real_inner_smul_right, inv_mul_cancel₀ hpos.ne']
    obtain ⟨x₀, hx₀, hx₀ne⟩ := hSnonzero
    have hxS := hnormalize x₀ hx₀ hx₀ne
    have hC0 : C.Pointed := .of_nonempty_of_isClosed ⟨_, hKC (hSK hxS)⟩ hCcl
    have hCG : Submodule.span ℝ (C : Set (V[d])) = ⊤ := by
      apply top_unique
      rw [← hsG]
      apply Submodule.span_mono
      intro x hx
      by_cases hx0 : x = 0
      · change x ∈ C
        simpa [hx0] using (show (0 : V[d]) ∈ C from hC0)
      · have hpos := inner_pos_of_mem_of_ne_zero hu hx0 (fun e he => hp e he x hx)
        change x ∈ C
        simpa only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] using
          C.smul_mem hpos (hKC (hSK (hnormalize x hx hx0)))
    have hCS : C.Salient := by
      intro x hx hx0 hneg
      have h₁ := inner_pos_of_mem_of_ne_zero hu hx0 (fun e he => hpair e he x hx)
      have h₂ := inner_pos_of_mem_of_ne_zero hu (neg_ne_zero.mpr hx0)
        (fun e he => hpair e he (-x) hneg)
      rw [inner_neg_right] at h₂
      linarith
    have hdim : Module.finrank ℝ (affineSpan ℝ K).direction = d := by
      apply le_antisymm
      · have hker : LinearMap.ker (innerₗ (V[d]) u) < ⊤ := by
          apply lt_top_iff_ne_top.mpr
          intro h
          have hx : ⟪u, ⟪u, x₀⟫⁻¹ • x₀⟫ = 0 :=
            LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : _ ∈ LinearMap.ker (innerₗ (V[d]) u))
          linarith [hSnorm _ hxS]
        have hbound := Submodule.finrank_mono (direction_le_normalization_ker hKnorm)
        have hlt := Submodule.finrank_lt_finrank_of_lt hker
        rw [finrank_top, finrank_euclideanSpace_fin] at hlt
        omega
      · calc
          d = Module.finrank ℝ (affineSpan ℝ S).direction := hd.symm
          _ ≤ Module.finrank ℝ (affineSpan ℝ K).direction :=
            Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hSK))
    exact ⟨C, hC0, hCcl, hCS, hCG, he0, heC, heS, heG, hpair, hu,
      (closure_cone_hull_slice hKc hKcl hKnorm).symm, hE, hdim, heSpan⟩

end MathlibExt.QuantumInformation.Foundations
