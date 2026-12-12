/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.ChannelRepresentations
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import MathlibExt.LinearAlgebra.Matrix.GramIsometry
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-!
# Prescribed transformations between pure states

## i. Overview

The input Gram matrix must factor entrywise as the output Gram matrix times a correlation
matrix. The correlation matrix records exactly the inner products of the environment kets.

## ii. Proof

For necessity, projection off the prescribed pure output annihilates each Kraus image. For
sufficiency, take environment vectors from a positive square root and match the resulting Gram
matrices by an isometry of spans. Extend it in a common padded space, then discard the auxiliary
coordinates. A fixed output accounts for the unused subspace and makes the map trace preserving.
-/

noncomputable section
open Matrix WithLp
open scoped Matrix ComplexOrder

namespace PhyslibExt.QuantumInfo.Channels.PureStateConversion

/-- Put a coordinate vector in Euclidean space. -/
private abbrev vec {α : Type*} (x : α → ℂ) := toLp 2 x
/-- Coordinate inner product, conjugating the first argument. -/
private abbrev ip {α : Type*} [Fintype α] (x y : α → ℂ) := star x ⬝ᵥ y
/-- The outer product of a vector with itself. -/
private abbrev proj {α : Type*} (x : α → ℂ) := vecMulVec x (star x)

private lemma inner_vec {α : Type*} [Fintype α] (x y : α → ℂ) :
    inner ℂ (vec x) (vec y) = ip x y := by
  simp [vec, ip, PiLp.inner_apply, dotProduct, mul_comm]

private lemma unit_ip {α : Type*} [Fintype α] (x : Ket α) : ip x.vec x.vec = 1 := by
  change ∑ j, star (x j) * x j = 1
  calc
    _ = ∑ j, (Complex.normSq (x j) : ℂ) := Finset.sum_congr rfl fun j _ ↦
      Complex.normSq_eq_conj_mul_self.symm
    _ = _ := by rw [← Complex.ofReal_sum, x.normalized]; rfl

/-- **Gram matrix of a labeled family of kets.** Its $(i,j)$ entry is $\langle x_i,x_j\rangle$,
conjugate-linear in $x_i$ and linear in $x_j$.

Source: A. Chefles, R. Jozsa and A. Winter, *On the existence of physical transformations between
sets of quantum states*, Int. J. Quantum Inf. 2 (2004), no. 1, 11–21,
[DOI](https://doi.org/10.1142/S0219749904000031), read in
[arXiv:quant-ph/0307227v1, p. 3](https://arxiv.org/pdf/quant-ph/0307227v1#page=3). -/
@[expose] public def ketGram {ι α : Type*} [Fintype α] (x : ι → Ket α) : Matrix ι ι ℂ :=
  Matrix.gram ℂ (fun i ↦ (WithLp.toLp 2 (x i).vec : EuclideanSpace ℂ α))

private lemma ketGram_entry {ι α : Type*} [Fintype α] (x : ι → Ket α) (i j) :
    ketGram x i j = ip (x i).vec (x j).vec := inner_vec ..

/-- **Gram entries in coordinates.** Entry $(i,j)$ is the sum of the conjugated amplitudes of
ket $i$ times the amplitudes of ket $j$ in the same basis.

Source: A. Chefles, R. Jozsa and A. Winter, *On the existence of physical transformations between
sets of quantum states*, Int. J. Quantum Inf. 2 (2004), no. 1, 11–21,
[DOI](https://doi.org/10.1142/S0219749904000031), read in
[arXiv:quant-ph/0307227v1, p. 3](https://arxiv.org/pdf/quant-ph/0307227v1#page=3). -/
public lemma ketGram_apply {ι α : Type*} [Fintype α] (x : ι → Ket α) (i j : ι) :
    ketGram x i j = ∑ a, star (x i a) * x j a := ketGram_entry x i j

private lemma pure_mat {α : Type*} [Fintype α] [DecidableEq α] (x : Ket α) :
    (MState.pure x).m = proj x.vec := by ext i j; rw [MState.pure_apply]; rfl

private lemma kraus_proj {α β κ : Type*} [Fintype α] [Fintype κ] (K : κ → Matrix β α ℂ)
    (x : α → ℂ) : MatrixMap.of_kraus K K (proj x) = ∑ k, proj (K k *ᵥ x) := by
  simp [MatrixMap.of_kraus, proj, mul_vecMulVec, vecMulVec_mul, star_mulVec]

-- A sum of positive outer products supported on a pure state has every column on that ray.
private lemma on_ray {κ β : Type*} [Fintype κ] [Fintype β] (v : Ket β)
    (z : κ → β → ℂ) (eq : ∑ k, proj (z k) = proj v.vec) :
    ∀ k, z k = ip v.vec (z k) • v.vec := by
  classical
  let A : Matrix β κ ℂ := of fun b k ↦ z k b
  let P := proj v.vec
  have gram : A * Aᴴ = P := by
    change _ = proj v.vec; rw [← eq]; ext i j
    simp [A, proj, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]
  have idem : P * P = P := by simp [P, proj, vecMulVec_mul_vecMulVec, unit_ip v]
  have zero : (1 - P) * A = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, gram, ← Matrix.mul_assoc,
      Matrix.sub_mul, Matrix.one_mul, idem, sub_self, Matrix.zero_mul]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at zero
  intro k; funext b; have e := congrFun₂ zero b k
  simpa [P, A, proj, ip, vecMulVec_apply, Matrix.mul_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc] using e

private lemma ip_kraus {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α]
    (K : κ → Matrix β α ℂ) (complete : ∑ k, (K k)ᴴ * K k = 1) (x y : α → ℂ) :
    ∑ k, ip (K k *ᵥ x) (K k *ᵥ y) = ip x y := by
  simp only [ip, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  have e := congrArg (fun A : Matrix α α ℂ ↦ star x ⬝ᵥ A *ᵥ y) complete
  simpa only [Matrix.sum_mulVec, dotProduct_sum, one_mulVec, dotProduct_mulVec, vecMul_vecMul]
    using e

private lemma forward {ι α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (x : ι → Ket α) (y : ι → Ket β) (Φ : CPTPMap α β)
    (rep : ∀ i, Φ (MState.pure (x i)) = MState.pure (y i)) :
    ∃ C : Matrix ι ι ℂ, C.PosSemidef ∧ (∀ i, C i i = 1) ∧ ketGram x = C ⊙ ketGram y := by
  obtain ⟨K, hK, complete⟩ := exists_kraus_of_cptpMap Φ
  let z (i : ι) (k : β × α) := K k *ᵥ (x i).vec
  let c (i : ι) (k : β × α) := ip (y i).vec (z i k)
  have ray (i k) : z i k = c i k • (y i).vec := by
    apply on_ray; have e := congrArg MState.m (rep i)
    rw [CPTPMap.mat_coe_eq_apply_mat, hK, pure_mat, pure_mat, kraus_proj] at e; exact e
  let C := Matrix.gram ℂ fun i ↦ vec (c i)
  have fact (i j) : ketGram x i j = C i j * ketGram y i j := by
    rw [ketGram_entry, ketGram_entry, ← ip_kraus K complete]; change ∑ k, ip (z i k) (z j k) = _
    simp_rw [ray]; change _ = inner ℂ (vec (c i)) (vec (c j)) * _; rw [inner_vec]
    simp [ip, smul_eq_mul, dotProduct, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  refine ⟨C, Matrix.posSemidef_gram .., fun i ↦ ?_, Matrix.ext fact⟩
  simpa only [ketGram_entry, unit_ip, mul_one] using (fact i i).symm

-- Apply span isometry in a common, padded Euclidean space. Only the span of the labeled
-- vectors is prescribed; dependent or repeated vectors need no separate cases.
private lemma align {ι γ : Type*} [Fintype γ] [DecidableEq γ] (u v : ι → γ → ℂ)
    (h : ∀ i j, ip (u i) (u j) = ip (v i) (v j)) :
    ∃ U : Matrix γ γ ℂ, Uᴴ * U = 1 ∧ ∀ i, U *ᵥ u i = v i := by
  classical
  let a (i) := vec (u i); let b (i) := vec (v i)
  have eq : Matrix.gram ℂ a = Matrix.gram ℂ b := by
    ext i j; exact (inner_vec _ _).trans ((h i j).trans (inner_vec _ _).symm)
  obtain ⟨e, he⟩ := (Matrix.gram_eq_iff_exists_linearIsometryEquiv_span a b).mp eq
  let S := Submodule.span ℂ (Set.range a)
  let L := (Submodule.span ℂ (Set.range b)).subtypeₗᵢ.comp e.toLinearIsometry
  let H := L.extend
  let U : Matrix γ γ ℂ := Matrix.toEuclideanLin.symm H.toLinearMap
  have act (x : γ → ℂ) : vec (U *ᵥ x) = H (vec x) := by
    change Matrix.toEuclideanLin U (vec x) = _; rw [LinearEquiv.apply_symm_apply]; rfl
  have col (k : γ) : vec (U.col k) = H (vec (Pi.single k 1)) := by
    simpa only [mulVec_single_one] using act (Pi.single k 1)
  have gramU : Uᴴ * U = 1 := by
    ext i j; rw [← inner_matrix_col_col]; change inner ℂ (vec (U.col i)) (vec (U.col j)) = _
    rw [col, col, H.inner_map_map, inner_vec]
    simp [ip, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]
  refine ⟨U, gramU, fun i ↦ ?_⟩
  let x : S := ⟨a i, Submodule.subset_span (Set.mem_range_self i)⟩
  have ex : H (a i) = b i := (L.extend_apply x).trans (he i)
  exact congrArg ofLp ((act _).trans ex)

private lemma backward {ι α β : Type*} [Finite ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β] (x : ι → Ket α) (y : ι → Ket β)
    (C : Matrix ι ι ℂ) (pos : C.PosSemidef) (diag : ∀ i, C i i = 1)
    (eq : ketGram x = C ⊙ ketGram y) :
    ∃ Φ : CPTPMap α β, ∀ i, Φ (MState.pure (x i)) = MState.pure (y i) := by
  classical
  let := Fintype.ofFinite ι
  let D := HermitianMat.sqrt (⟨C, pos.isHermitian⟩ : HermitianMat ι ℂ)
  have sq : D.matᴴ * D.mat = C := by
    rw [HermitianMat.conjTranspose_mat]
    exact HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr pos)
  let c (i : ι) := D.mat.col i
  have cp (i j) : ip (c i) (c j) = C i j := congrFun₂ sq i j
  let embed (i : ι) : α ⊕ (β × ι) → ℂ := Sum.elim (x i).vec (fun _ ↦ 0)
  let target (i : ι) : α ⊕ (β × ι) → ℂ := Sum.elim (fun _ ↦ 0) (fun p ↦ (y i).vec p.1 * c i p.2)
  have same (i j) : ip (embed i) (embed j) = ip (target i) (target j) := by
    have e := congrFun₂ eq i j
    change ketGram x i j = C i j * ketGram y i j at e
    rw [ketGram_entry, ketGram_entry, ← cp] at e
    calc
      _ = ip (x i).vec (x j).vec := by simp [embed, ip, dotProduct, Fintype.sum_sum_type]
      _ = ip (c i) (c j) * ip (y i).vec (y j).vec := e
      _ = _ := by
        simp [target, ip, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  obtain ⟨U, hu, mapU⟩ := align embed target same
  let o := Classical.choice ‹Nonempty β›
  -- The right-hand block is the dilation on the labeled inputs. Route the other block to a
  -- fixed output ket; these extra Kraus operators vanish on the labeled inputs.
  let K : ι ⊕ α → Matrix β α ℂ := Sum.elim
    (fun k ↦ of fun b a ↦ U (.inr (b, k)) (.inl a))
    (fun j ↦ of fun b a ↦ if b = o then U (.inl j) (.inl a) else 0)
  have complete : ∑ k, (K k)ᴴ * K k = 1 := by
    ext i j; have h := congrFun₂ hu (Sum.inl i) (Sum.inl j)
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.one_apply, Sum.inl.injEq] at h
    suffices (∑ k : ι, ∑ b : β, star (U (.inr (b, k)) (.inl i)) * U (.inr (b, k)) (.inl j)) +
        (∑ a : α, star (U (.inl a) (.inl i)) * U (.inl a) (.inl j)) =
        (if i = j then 1 else 0) by
      simpa [K, Fintype.sum_sum_type, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply,
        conjTranspose_apply] using this
    rw [Finset.sum_comm, add_comm]; exact h
  have act (i k) : K (.inl k) *ᵥ (x i).vec = c i k • (y i).vec := by
    funext b; have h := congrFun (mapU i) (.inr (b, k))
    simpa [embed, target, K, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm] using h
  have zero (i j) : K (.inr j) *ᵥ (x i).vec = 0 := by
    funext b; by_cases h : b = o
    · simpa [embed, target, K, mulVec, dotProduct, Fintype.sum_sum_type, h] using
        congrFun (mapU i) (.inl j)
    · simp [K, mulVec, dotProduct, h]
  refine ⟨ofKraus K complete, fun i ↦ MState.ext_m ?_⟩
  rw [CPTPMap.mat_coe_eq_apply_mat, ofKraus_map, pure_mat, pure_mat, kraus_proj,
    Fintype.sum_sum_type]
  simp_rw [act, zero]; simp only [proj, star_zero, vecMulVec_zero, Finset.sum_const_zero, add_zero]
  ext b d; have e := (cp i i).trans (diag i)
  change ∑ k, star (c i k) * c i k = 1 at e
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_mul']
  calc _ = (∑ k, star (c i k) * c i k) * ((y i).vec b * star ((y i).vec d)) := by
             rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
       _ = _ := by rw [e, one_mul]

/-- **Deterministic conversion of a finite family of pure states.** Let $x_i$ and $y_i$ be
normalized kets in nonzero finite-dimensional input and output spaces. A single quantum channel
sends each projector $|x_i\rangle\langle x_i|$ to $|y_i\rangle\langle y_i|$ if and only if
$G_x=C\circ G_y$ for some positive semidefinite $C$ with diagonal one, where $\circ$ denotes
entrywise multiplication. The kets need not be linearly independent or distinct.

Source: A. Chefles, R. Jozsa and A. Winter, *On the existence of physical transformations between
sets of quantum states*, Int. J. Quantum Inf. 2 (2004), no. 1, 11–21,
[DOI](https://doi.org/10.1142/S0219749904000031), read in
[arXiv:quant-ph/0307227v1, Theorem 2, p. 4](https://arxiv.org/pdf/quant-ph/0307227v1#page=4),
with the Gram convention and Property 2 on p. 3. The authors credit Uhlmann and Chefles
[11, 12] (not read). The empty-family case is proved here. -/
public theorem exists_channel_iff {ι α β : Type*} [Finite ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β] (x : ι → Ket α) (y : ι → Ket β) :
    (∃ Φ : CPTPMap α β, ∀ i, Φ (MState.pure (x i)) = MState.pure (y i)) ↔
    ∃ C : Matrix ι ι ℂ, C.PosSemidef ∧ (∀ i, C i i = 1) ∧ ketGram x = C ⊙ ketGram y := by
  classical
  constructor
  · exact fun ⟨Φ, h⟩ ↦ forward x y Φ h
  · rintro ⟨C, p, d, e⟩
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      exact ⟨CPTPMap.replacement (MState.pure (Ket.basis (Classical.choice ‹Nonempty β›))),
        fun i ↦ (empty.false i).elim⟩
    | inr _ => exact backward x y C p d e

end PhyslibExt.QuantumInfo.Channels.PureStateConversion
