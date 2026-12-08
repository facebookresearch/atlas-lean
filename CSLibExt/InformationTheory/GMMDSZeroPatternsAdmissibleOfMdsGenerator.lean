/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# MDS generators satisfy the GM-MDS condition

Necessity concerns an arbitrary generator over any field: if a generator matrix has the
prescribed zeros and its row code has dimension `k` and minimum distance `n - k + 1`,
then the zero pattern is admissible.

## References

* S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018,
  §1 (the MDS condition and generic realization), <https://arxiv.org/abs/1803.02523>.
-/

public section

namespace Cslib.CodingTheory.GMMDS

private theorem vecMulLinear_injective {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F)
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k) :
    Function.Injective G.vecMulLinear := by
  have hdom : Module.finrank F (Fin k → F) = k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
  rw [LinearCode.ofGenerator] at hdim
  have hker0 : Module.finrank F ↥G.vecMulLinear.ker = 0 := by omega
  have hkerbot : G.vecMulLinear.ker = ⊥ := Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hkerbot

private noncomputable def restrictEncode {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) : (↥I → F) →ₗ[F] (Fin n → F) :=
  G.vecMulLinear.comp
    (Function.ExtendByZero.linearMap F F (Subtype.val : ↥I → Fin k))

private theorem restrictEncode_injective {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k) :
    Function.Injective (restrictEncode (F := F) G I) :=
  (vecMulLinear_injective G hdim).comp
    (Function.extend_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : ↥I → Fin k)) 0)

private theorem restrictEncode_range_le {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k)) :
    (restrictEncode (F := F) G I).range ≤ LinearCode.ofGenerator G := by
  intro y hy
  obtain ⟨m, rfl⟩ := hy
  exact ⟨(Function.ExtendByZero.linearMap F F (Subtype.val : ↥I → Fin k)) m, rfl⟩

private theorem restrictEncode_finrank {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k) :
    Module.finrank F ↥(restrictEncode (F := F) G I).range = I.card := by
  rw [LinearMap.finrank_range_of_inj (restrictEncode_injective G I hdim),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private theorem restrictEncode_vanishes {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Finset (Fin k))
    (Z : Fin k → Finset (Fin n)) (hZ : ∀ i, ∀ j ∈ Z i, G i j = 0)
    (m : ↥I → F) (j : Fin n) (hj : ∀ i ∈ I, j ∈ Z i) :
    (restrictEncode (F := F) G I) m j = 0 := by
  have h1 : (restrictEncode (F := F) G I) m j
      = ∑ i, ((Function.ExtendByZero.linearMap F F
          (Subtype.val : ↥I → Fin k)) m i) * G i j := by
    rw [restrictEncode, LinearMap.comp_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_apply_eq_sum]
  rw [h1]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ I
  · have hG : G i j = 0 := hZ i j (hj i hi)
    rw [hG, mul_zero]
  · have he : ((Function.ExtendByZero.linearMap F F
        (Subtype.val : ↥I → Fin k)) m i) = 0 := by
      rw [Function.ExtendByZero.linearMap_apply, Function.extend_val_apply' hi,
        Pi.zero_apply]
    rw [he, zero_mul]

private noncomputable def restrictToR {F : Type*} [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (R : Finset (Fin n)) : ↥V →ₗ[F] (↥R → F) where
  toFun c := fun r => c.val r.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictToR_apply {F : Type*} [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (R : Finset (Fin n)) (c : ↥V) (r : ↥R) :
    (restrictToR (F := F) V R) c r = c.val r.val := rfl

/-- **MDS generators satisfy the GM-MDS condition.** Let `0 < k ≤ n`, let `F` be any field, and
prescribe a set `Z i` of zero columns in each of the `k` rows. If a generator matrix over `F` is
zero at every prescribed entry and its row code has dimension `k` and minimum distance
`n - k + 1`, then `Z` satisfies the GM-MDS condition.

Source: S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, §1,
<https://arxiv.org/abs/1803.02523>. -/
public theorem admissible_of_mds_generator {F : Type*} [Field F] [DecidableEq F]
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n))
    (G : Matrix (Fin k) (Fin n) F) (hZ : ∀ i, ∀ j ∈ Z i, G i j = 0)
    (hdim : Module.finrank F (LinearCode.ofGenerator G) = k)
    (hdist : (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞)) :
    IsAdmissible Z := by
  intro I hI
  have _ := hk
  set J := Finset.univ.filter (fun j => ∀ i ∈ I, j ∈ Z i) with hJdef
  have hJsub : J ⊆ Finset.univ := Finset.filter_subset _ _
  have hJcard_le : J.card ≤ n := by
    have hle := Finset.card_le_card hJsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  by_cases hs : J.card ≤ k
  · have hCcard : (Finset.univ \ J).card = n - J.card := by
      rw [Finset.card_sdiff_of_subset hJsub, Finset.card_univ, Fintype.card_fin]
    have hD_le : n - k ≤ (Finset.univ \ J).card := by
      rw [hCcard]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hD_le
    set R := (Finset.univ \ J) \ S with hRdef
    have hRcard : R.card = k - J.card := by
      rw [hRdef, Finset.card_sdiff_of_subset hSsub, hCcard, hScard]
      omega
    have hfinj : Function.Injective
        (restrictToR (F := F) (restrictEncode (F := F) G I).range R) := by
      intro x y hxy
      have hval_eq : x.val = y.val := by
        by_contra hne
        obtain ⟨mx, hmx⟩ := x.property
        obtain ⟨my, hmy⟩ := y.property
        have hvanx : ∀ j ∈ J, x.val j = 0 := by
          intro j hj
          rw [← hmx]
          apply restrictEncode_vanishes G I Z hZ mx j
          rw [hJdef] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj
        have hvany : ∀ j ∈ J, y.val j = 0 := by
          intro j hj
          rw [← hmy]
          apply restrictEncode_vanishes G I Z hZ my j
          rw [hJdef] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj
        have hagree : ∀ r : ↥R, x.val r.val = y.val r.val := by
          intro r
          have hr := congrFun hxy r
          simp only [restrictToR_apply] at hr
          exact hr
        have hsub : Finset.univ.filter (fun j => x.val j ≠ y.val j) ⊆ S := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hjJ : j ∈ J
          · exfalso
            exact hj (by rw [hvanx j hjJ, hvany j hjJ])
          · have hjUJ : j ∈ Finset.univ \ J :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjJ⟩
            by_cases hsS : j ∈ S
            · exact hsS
            · exfalso
              have hjR : j ∈ R := by
                rw [hRdef]
                exact Finset.mem_sdiff.mpr ⟨hjUJ, hsS⟩
              have heq := hagree ⟨j, hjR⟩
              exact hj heq
        have hdist_le : hammingDist x.val y.val ≤ S.card :=
          Finset.card_le_card hsub
        rw [hScard] at hdist_le
        have hxC : x.val ∈ LinearCode.ofGenerator G :=
          restrictEncode_range_le G I x.property
        have hyC : y.val ∈ LinearCode.ofGenerator G :=
          restrictEncode_range_le G I y.property
        have hd_le : ((n - k + 1 : ℕ) : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist := by
          rw [hdist]
        have hge : ((n - k + 1 : ℕ) : ℕ∞)
            ≤ ((hammingDist x.val y.val : ℕ) : ℕ∞) :=
          LinearCode.le_minDist_iff.mp hd_le _ hxC _ hyC hne
        have hnat : n - k + 1 ≤ hammingDist x.val y.val :=
          WithTop.coe_le_coe.mp hge
        omega
      exact Subtype.ext hval_eq
    have hfrange : Module.finrank F ↥(restrictEncode (F := F) G I).range = I.card :=
      restrictEncode_finrank G I hdim
    have h1 : Module.finrank F
        ↥(restrictToR (F := F) (restrictEncode (F := F) G I).range R).range
        = Module.finrank F ↥(restrictEncode (F := F) G I).range :=
      LinearMap.finrank_range_of_inj hfinj
    have h2 : Module.finrank F
        ↥(restrictToR (F := F) (restrictEncode (F := F) G I).range R).range
        ≤ Module.finrank F (↥R → F) :=
      Submodule.finrank_le _
    have h3 : Module.finrank F (↥R → F) = R.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  · have hlt : k < J.card := lt_of_not_ge hs
    obtain ⟨i₀, hi₀⟩ := hI
    have hrow_mem : G.row i₀ ∈ LinearCode.ofGenerator G := by
      have h : Matrix.vecMul ((Pi.single i₀ (1 : F)) : Fin k → F) G = G.row i₀ :=
        Matrix.single_one_vecMul i₀ G
      rw [← h]
      exact LinearCode.encode_mem_ofGenerator G _
    have hrow_ne : G.row i₀ ≠ 0 := by
      have hinj := vecMulLinear_injective G hdim
      have hsingle : ((Pi.single i₀ (1 : F)) : Fin k → F) ≠ 0 := by
        intro hz
        have h1 := congrFun hz i₀
        simp [Pi.single_eq_same] at h1
      have h : Matrix.vecMul ((Pi.single i₀ (1 : F)) : Fin k → F) G = G.row i₀ :=
        Matrix.single_one_vecMul i₀ G
      intro hz
      have hz2 : Matrix.vecMul ((Pi.single i₀ (1 : F)) : Fin k → F) G = 0 := by
        rw [h, hz]
      have h0 : G.vecMulLinear ((Pi.single i₀ (1 : F)) : Fin k → F) = 0 := by
        rw [Matrix.vecMulLinear_apply, hz2]
      have h0b : G.vecMulLinear ((Pi.single i₀ (1 : F)) : Fin k → F)
          = G.vecMulLinear 0 := by
        rw [h0, map_zero]
      have := hinj h0b
      exact hsingle this
    have hvan : ∀ j ∈ J, G.row i₀ j = 0 := by
      intro j hj
      rw [hJdef] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hZ i₀ j (hj i₀ hi₀)
    have hweight_le : hammingNorm (G.row i₀) ≤ (Finset.univ \ J).card := by
      have hsub : Finset.univ.filter (fun j => G.row i₀ j ≠ 0) ⊆ Finset.univ \ J := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hjJ
        exact hj (hvan j hjJ)
      exact Finset.card_le_card hsub
    have hcompl : (Finset.univ \ J).card = n - J.card := by
      rw [Finset.card_sdiff_of_subset hJsub, Finset.card_univ, Fintype.card_fin]
    have hw_le : hammingNorm (G.row i₀) ≤ n - J.card := hcompl ▸ hweight_le
    have hd_le : ((n - k + 1 : ℕ) : ℕ∞) ≤ (LinearCode.ofGenerator G).minWeight := by
      rw [← LinearCode.minDist_eq_minWeight, hdist]
    have hmem_le : (LinearCode.ofGenerator G).minWeight ≤ ((hammingNorm (G.row i₀) : ℕ) : ℕ∞) :=
      LinearCode.minWeight_le hrow_mem hrow_ne
    have hge : ((n - k + 1 : ℕ) : ℕ∞) ≤ ((hammingNorm (G.row i₀) : ℕ) : ℕ∞) :=
      hd_le.trans hmem_le
    have hnat : n - k + 1 ≤ hammingNorm (G.row i₀) := WithTop.coe_le_coe.mp hge
    have hcontra : n - k + 1 ≤ n - J.card := hnat.trans hw_le
    have hfalse : False := by omega
    exact False.elim hfalse

end Cslib.CodingTheory.GMMDS
