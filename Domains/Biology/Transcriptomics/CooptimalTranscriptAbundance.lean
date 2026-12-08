/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.ReferenceAbundanceFiber

/-!
# Linear-programming ranges of co-optimal transcript abundances

`rawFiber` fixes contiguous phasing-path totals for nonnegative raw abundances without
fixing total molecular abundance. The main theorem normalizes feasible abundances to
reuse the affinity model's fragment-law and likelihood results, proves compactness and
convexity, and obtains attained coordinate ranges in raw units.

H. Zheng, C. Ma and C. Kingsford, "Deriving ranges of optimal estimated transcript
expression due to nonidentifiability", Journal of Computational Biology 29(2) (2022), 121–139,
Sections 2.1, 2.2 and 2.5, https://doi.org/10.1089/cmb.2021.0444;
C. Ma, H. Zheng and C. Kingsford, "Exact transcript quantification over splice graphs",
Algorithms for Molecular Biology 16:5 (2021), Methods, "Reparameterization", Lemma 2,
Equation (1) and Theorem 1, https://doi.org/10.1186/s13015-021-00184-7.
-/

@[expose] public section

namespace WantedExt.Biology.CooptimalTranscriptAbundanceWanted

open Domains.Biology.Transcriptomics.ReferenceAbundanceFiber Set Matrix Convexity
open scoped NNReal

/-- Nonnegative raw transcript abundances with the anchor's contiguous phasing-path totals.
There is no constraint on total molecular abundance. -/
def rawFiber {V E J I : Type*} [Fintype J] [DecidableEq E]
    (P : Panel V E J I) (c : J → ℝ) : Set (J → ℝ) :=
  {d | (∀ j, 0 ≤ d j) ∧ incidence P *ᵥ d = incidence P *ᵥ c}

/-- On a finite reference transcript panel with finitely many fragments and phasing paths,
equal raw phasing totals give the same fragment law and preserve maximum iid likelihood.
Each fragment maps to one phasing path, every phasing row is represented by a fragment,
and the affinity is the same nonnegative value on every compatible transcript.
Effective lengths are the strictly positive affinity-column sums in `U`; selection
weights molecule fractions by these lengths and conditional emission divides by them.

The nonzero raw anchor is `t • τ.weights`, with `t > 0`. Every nonzero nonnegative raw vector
has such a representation by its positive total and normalized molecule fractions. Normalization
is used only to apply `U.copyLaw` and `U.copyLikelihood`; the feasible set and range endpoints
remain in raw-abundance units, and feasible vectors may have different total abundances.
Positive column sums and `hU` ensure that each transcript occurs in a phasing constraint,
so this nonempty finite-dimensional feasible polytope is compact as well as convex.

For each transcript, minimizing and maximizing its linear coordinate over this polytope
attains both range endpoints (two linear programs). Its coordinate image is the entire closed
interval between them. When the anchor is a maximum-likelihood estimate, every vector attaining
an intermediate value is also optimal. This implication does not assert that the polytope
contains every likelihood maximizer.

Sources: H. Zheng, C. Ma and C. Kingsford, "Deriving ranges of optimal estimated transcript
expression due to nonidentifiability", Journal of Computational Biology 29(2) (2022), 121–139,
Sections 2.1, 2.2 and 2.5, https://doi.org/10.1089/cmb.2021.0444;
C. Ma, H. Zheng and C. Kingsford, "Exact transcript quantification over splice graphs",
Algorithms for Molecular Biology 16:5 (2021), Methods, "Reparameterization", Lemma 2,
Equation (1) and Theorem 1, https://doi.org/10.1186/s13015-021-00184-7. -/
public theorem linearProgrammingRange_of_equal_phasing_totals
    {V E J I Z : Type*} [Fintype J] [Fintype I] [Fintype Z] [DecidableEq E]
    (P : Panel V E J I) (U : Affinity Z J) (phasing : Z → I) (a : Z → ℝ≥0)
    (hphasing : Function.Surjective phasing)
    (hU : ∀ z j, U.mass z j = (a z : ℝ) * incidence P (phasing z) j)
    (τ : StdSimplex ℝ J) (t : ℝ) (ht : 0 < t) (reads : List Z) :
    let S := rawFiber P (t • (τ.weights : J → ℝ))
    (∀ d ∈ S, ∃ s > (0 : ℝ), ∃ σ : StdSimplex ℝ J,
      d = s • (σ.weights : J → ℝ) ∧ U.copyLaw σ = U.copyLaw τ) ∧
    (IsMaxOn (U.copyLikelihood reads) univ τ →
      ∀ (σ : StdSimplex ℝ J) (s : ℝ), 0 < s →
        s • (σ.weights : J → ℝ) ∈ S → IsMaxOn (U.copyLikelihood reads) univ σ) ∧
    IsCompact S ∧ Convex ℝ S ∧
    (∀ j : J, ∃ x ∈ S, ∃ y ∈ S,
      IsMinOn (fun d : J → ℝ ↦ d j) S x ∧
      IsMaxOn (fun d : J → ℝ ↦ d j) S y ∧
      x j ≤ y j ∧ (fun d ↦ d j) '' S = Icc (x j) (y j))
    := by
  classical
  let c : J → ℝ := t • (τ.weights : J → ℝ)
  let S := rawFiber P c
  let φ : Matrix Z I ℝ≥0 := fun z i ↦ if i = phasing z then a z else 0
  have hu : U.mass = φ.map (fun x ↦ (x : ℝ)) * incidence P := by
    ext z j
    rw [hU, Matrix.mul_apply]
    simp [φ, Matrix.map, apply_ite]
  have hnonneg : ∀ i j, 0 ≤ incidence P i j := by
    intro i j
    unfold incidence
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hc : c ∈ S := ⟨fun j ↦ mul_nonneg ht.le (τ.weights_nonneg j), rfl⟩
  have hcover : ∀ j, ∃ i, incidence P i j = 1 := by
    intro j
    obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun z _ ↦ U.nonneg z j)).mp (U.column_pos j)
    refine ⟨phasing z, ?_⟩
    rw [hU] at hz
    unfold incidence at hz ⊢
    split_ifs with h
    · rfl
    · simp [h] at hz
  have hpositive : ∀ d ∈ S, 0 < ∑ j, d j := by
    intro d hd
    have hsum : 0 ≤ ∑ j, d j := Finset.sum_nonneg (fun j _ ↦ hd.1 j)
    apply lt_of_le_of_ne hsum
    intro he
    have hd0 : d = 0 := by
      funext j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd.1 j)).mp he.symm
        j (Finset.mem_univ j)
    have hm : U.mass *ᵥ d = U.mass *ᵥ c := by
      rw [hu, ← mulVec_mulVec, ← mulVec_mulVec, hd.2]
    have hz : t * U.totalMass τ = 0 := by
      have hs := congrArg (fun v : Z → ℝ ↦ ∑ z, v z) hm
      simpa [hd0, c, mulVec_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, ← U.totalMass_eq_sum τ] using hs.symm
    exact (mul_pos ht (U.totalMass_pos τ)).ne' hz
  have hnormalize : ∀ d ∈ S, ∃ s > (0 : ℝ), ∃ σ : StdSimplex ℝ J,
      d = s • (σ.weights : J → ℝ) := by
    intro d hd
    let s := ∑ j, d j
    have hs : 0 < s := hpositive d hd
    let σ : StdSimplex ℝ J := {
      weights := Finsupp.equivFunOnFinite.symm (fun j ↦ d j / s)
      nonneg := fun j ↦ div_nonneg (hd.1 j) hs.le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ j, d j / s = 1
        rw [← Finset.sum_div]
        exact div_self hs.ne' }
    refine ⟨s, hs, σ, ?_⟩
    funext j
    change d j = s * (d j / s)
    exact (mul_div_cancel₀ (d j) hs.ne').symm
  have hclosed : IsClosed S := by
    change IsClosed (Ici (0 : J → ℝ) ∩ (incidence P).mulVec ⁻¹' {incidence P *ᵥ c})
    exact isClosed_Ici.inter
      (isClosed_singleton.preimage (continuous_const.matrix_mulVec continuous_id))
  have hbound : ∃ b : J → ℝ, S ⊆ Icc 0 b := by
    choose row hrow using hcover
    choose fragment hfragment using hphasing
    refine ⟨fun j ↦ (incidence P *ᵥ c) (phasing (fragment (row j))), ?_⟩
    intro d hd
    refine ⟨hd.1, fun j ↦ ?_⟩
    have hj := Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset J)) ↦
        mul_nonneg (hnonneg (row j) k) (hd.1 k)) (Finset.mem_univ j)
    change d j ≤ (incidence P *ᵥ c) (phasing (fragment (row j)))
    rw [hfragment (row j), ← hd.2]
    simpa only [mulVec, dotProduct, hrow j, one_mul] using hj
  obtain ⟨b, hb⟩ := hbound
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hb
  have hconvex : Convex ℝ S := by
    change Convex ℝ (Ici (0 : J → ℝ) ∩ (incidence P).mulVec ⁻¹' {incidence P *ᵥ c})
    exact (convex_Ici _).inter
      ((convex_singleton _).linear_preimage (incidence P).mulVecLin)
  refine ⟨?_, ?_, hcompact, hconvex, ?_⟩
  · intro d hd
    obtain ⟨s, hs, σ, he⟩ := hnormalize d hd
    refine ⟨s, hs, σ, he, ?_⟩
    apply U.copyLaw_eq_of_proportional P hu (div_pos ht hs)
    exact (raw_totals_eq_iff P σ τ hs).mp (he ▸ hd.2)
  · intro hτ σ s hs hσ
    apply U.copyOptimal_on_proportionalFiber P hu reads hτ
    exact (U.mem_proportionalFiber_iff_raw P hu σ τ ht).mpr ⟨s, hs, hσ.2⟩
  · intro j
    let R := (fun d : J → ℝ ↦ d j) '' S
    have hrcompact : IsCompact R := hcompact.image (continuous_apply j)
    have hrnonempty : R.Nonempty := ⟨c j, c, hc, rfl⟩
    have hrconnected : IsConnected R := ⟨hrnonempty,
      (hconvex.linear_image (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ)).ordConnected.isPreconnected⟩
    have hrange : R = Icc (sInf R) (sSup R) :=
      eq_Icc_of_connected_compact hrconnected hrcompact
    obtain ⟨x, hx, hxj⟩ := hrcompact.sInf_mem hrnonempty
    obtain ⟨y, hy, hyj⟩ := hrcompact.sSup_mem hrnonempty
    change x j = sInf R at hxj
    change y j = sSup R at hyj
    have hmem : ∀ d ∈ S, d j ∈ Icc (sInf R) (sSup R) := by
      intro d hd
      rw [← hrange]
      exact mem_image_of_mem _ hd
    refine ⟨x, hx, y, hy, ?_, ?_, ?_, ?_⟩
    · exact isMinOn_iff.mpr fun d hd ↦ hxj.symm ▸ (hmem d hd).1
    · exact isMaxOn_iff.mpr fun d hd ↦ hyj.symm ▸ (hmem d hd).2
    · rw [hxj]
      exact (hmem y hy).1
    · rw [hxj, hyj]
      exact hrange

end WantedExt.Biology.CooptimalTranscriptAbundanceWanted
