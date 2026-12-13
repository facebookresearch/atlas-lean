/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.Fidelity
public import QuantumInfo.States.Ensemble
import PhyslibExt.QuantumInfo.TraceNormDuality
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Fidelity with separable states

## i. Overlap with a fixed factor

Ensemble amplitudes are columns of a rectangular matrix. The trace norm of the overlap
matrix depends only on the two density states. Rotating the other factor on a large enough
auxiliary system attains this norm for any fixed separable decomposition.

## ii. Optimizing the product factors

The largest squared overlap of a pure state with a product ket is the largest eigenvalue
of its reduced state. Reweighting the product kets realizes the ensemble average of those
eigenvalues, not just the square of an average of their square roots.
-/

noncomputable section
open Matrix Set Ensemble
open scoped Matrix MatrixOrder ComplexOrder Kronecker InnerProductSpace
namespace PhyslibExt.QuantumInfo.SeparableFidelity

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
/-- Include the left coordinate space. -/
private def linc (ι κ : Type) [DecidableEq ι] : Matrix (ι ⊕ κ) ι ℂ :=
  of fun p j ↦ p.elim (fun i ↦ (1 : Matrix ι ι ℂ) i j) (fun _ ↦ 0)
/-- Include the right coordinate space. -/
private def rinc (ι κ : Type) [DecidableEq κ] : Matrix (ι ⊕ κ) κ ℂ :=
  of fun p j ↦ p.elim (fun _ ↦ 0) (fun i ↦ (1 : Matrix κ κ ℂ) i j)
private lemma adj_norm (M : Matrix ι κ ℂ) : Mᴴ.traceNorm = M.traceNorm := by
  classical
  let L := linc ι κ; let R := rinc ι κ
  have hl : L.Isometry := by
    change Lᴴ * L = 1; ext i j
    simp [L, linc, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, conjTranspose_apply, eq_comm]
  have hr : R.Isometry := by
    change Rᴴ * R = 1; ext i j
    simp [R, rinc, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, conjTranspose_apply, eq_comm]
  let Z := L * M * Rᴴ
  have eq : Zᴴ = R * Mᴴ * Lᴴ := by simp [Z, conjTranspose_mul, Matrix.mul_assoc]
  calc Mᴴ.traceNorm = (R * Mᴴ * Lᴴ).traceNorm := by
         rw [traceNorm_isometry_right hl, traceNorm_isometry_left hr]
       _ = Z.traceNorm := by rw [← eq, traceNorm_conjTranspose]
       _ = _ := by
         rw [show Z = L * M * Rᴴ from rfl, traceNorm_isometry_right hr, traceNorm_isometry_left hl]
private lemma gram_norm (L : Matrix ι κ ℂ) (R : Matrix μ κ ℂ)
    (h : Lᴴ * L = Rᴴ * R) (M : Matrix κ ν ℂ) :
    (L * M).traceNorm = (R * M).traceNorm := by
  have e (t : Type) [Fintype t] (A : Matrix t κ ℂ) : (A * M)ᴴ * (A * M) = Mᴴ * ((Aᴴ * A) * M) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold Matrix.traceNorm; rw [e _ L, e _ R, h]
private lemma overlap_norm [DecidableEq ι] (ρ σ : MState ι) (X Y : Matrix ι κ ℂ)
    (hx : X * Xᴴ = ρ.m) (hy : Y * Yᴴ = σ.m) : (Xᴴ * Y).traceNorm = ρ.fidelity σ := by
  let R := ρ.M.sqrt.mat; let S := σ.M.sqrt.mat
  have hr : Rᴴ * R = ρ.m := by rw [show Rᴴ = R from ρ.M.sqrt.H]; exact HermitianMat.sqrt_sq ρ.nonneg
  have hs : Sᴴ * S = σ.m := by rw [show Sᴴ = S from σ.M.sqrt.H]; exact HermitianMat.sqrt_sq σ.nonneg
  have x : Xᴴᴴ * Xᴴ = Rᴴ * R := by rw [conjTranspose_conjTranspose, hx, hr]
  have y : Yᴴᴴ * Yᴴ = Sᴴ * S := by rw [conjTranspose_conjTranspose, hy, hs]
  rw [gram_norm Xᴴ R x Y, ← adj_norm (R * Y), conjTranspose_mul, show Rᴴ = R from ρ.M.sqrt.H,
    gram_norm Yᴴ S y R, ρ.fidelity_eq_traceNorm_sqrt_mul_sqrt]
private lemma overlap_le [DecidableEq ι] (ρ σ : MState ι) (X Y : Matrix ι κ ℂ)
    (hx : X * Xᴴ = ρ.m) (hy : Y * Yᴴ = σ.m) : ‖(Xᴴ * Y).trace‖ ≤ ρ.fidelity σ := by
  classical
  rw [← overlap_norm ρ σ X Y hx hy]; apply (TraceNormDuality.traceNorm_eq_max_norm_tr_U _).2
  exact ⟨1, by simp⟩
/-- Append zero columns on the physical-index summand, retaining the old labels on the right. -/
private def pad (Y : Matrix ι κ ℂ) : Matrix ι (ι ⊕ κ) ℂ := of fun i j ↦ j.elim (fun _ ↦ 0) (Y i)
private lemma pad_gram (Y : Matrix ι κ ℂ) : pad Y * (pad Y)ᴴ = Y * Yᴴ := by
  ext i j; simp [pad, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type]
private lemma fixed_factor [DecidableEq ι] (ρ σ : MState ι) (Y : Matrix ι κ ℂ) (hy : Y * Yᴴ = σ.m) :
    ∃ X : Matrix ι (ι ⊕ κ) ℂ, X * Xᴴ = ρ.m ∧ ‖(Xᴴ * pad Y).trace‖ = ρ.fidelity σ := by
  classical
  -- Keep Y fixed while rotating the square-root factor on the padded label space.
  let Z : Matrix ι (ι ⊕ κ) ℂ := of fun i j ↦ j.elim (ρ.M.sqrt.mat i) (fun _ ↦ 0)
  have hz : Z * Zᴴ = ρ.m := by
    rw [← show ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m from HermitianMat.sqrt_sq ρ.nonneg]; ext i j
    simp only [Z, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl; intro k _
    rw [show star (ρ.M.sqrt.mat j k) = ρ.M.sqrt.mat k j from congrFun₂ ρ.M.sqrt.H.eq k j]
  obtain ⟨⟨U, hu⟩, _⟩ := TraceNormDuality.traceNorm_eq_max_norm_tr_U (Zᴴ * pad Y)
  refine ⟨Z * U.val, ?_, ?_⟩
  · have h : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.2
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.val U.valᴴ, h, Matrix.one_mul, hz]
  · rw [conjTranspose_mul, Matrix.mul_assoc, hu]
    exact overlap_norm ρ σ _ _ hz ((pad_gram Y).trans hy)

/-- Compact hull of a compact set in a real finite-dimensional space, using at most one more
than its dimension many points. We take the finite union over all smaller simplex sizes. -/
private lemma compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let N := Module.finrank ℝ E + 1
  let simplex (k : ℕ) := {p : Fin k → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}
  have cp (k : ℕ) : IsCompact (simplex k) := by
    have eq : simplex k = Icc (0 : Fin k → ℝ) 1 ∩ {p | ∑ i, p i = 1} := by
      ext p; constructor
      · rintro ⟨hp, hs⟩
        exact ⟨⟨hp, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hp j)
          (Finset.mem_univ i)).trans_eq hs⟩, hs⟩
      · rintro ⟨⟨hp, _⟩, hs⟩; exact ⟨hp, hs⟩
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)) continuous_const)
  let piece (k : Fin (N + 1)) : Set E :=
    (fun z : (Fin k.val → ℝ) × (Fin k.val → E) ↦ ∑ j, z.1 j • z.2 j) ''
    (simplex k.val ×ˢ Set.univ.pi (fun _ ↦ s))
  have hc (k) : IsCompact (piece k) := by
    apply ((cp _).prod (isCompact_univ_pi (fun _ ↦ hs))).image; fun_prop
  have eq : convexHull ℝ s = ⋃ k, piece k := by
    ext x; constructor
    · intro hx
      obtain ⟨α, inst, g, p, hg, hind, hp, hw, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin α).symm
      have le : Fintype.card α ≤ N :=
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let k : Fin (N + 1) := ⟨_, Nat.lt_succ_of_le le⟩
      refine Set.mem_iUnion.mpr ⟨k, ⟨(p ∘ e, g ∘ e), ⟨⟨fun j ↦ (hp _).le,
        (e.sum_comp p).trans hw⟩, fun j _ ↦ hg (Set.mem_range_self _)⟩, ?_⟩⟩
      exact (e.sum_comp (fun i ↦ p i • g i)).trans hx
    · intro hx; obtain ⟨k, ⟨⟨p, g⟩, ⟨hp, hg⟩, rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype p g hp.1 hp.2 (fun i ↦ hg i (Set.mem_univ i)) rfl
  rw [eq]; exact isCompact_iUnion hc

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
/-- The compact family of products of two (possibly mixed) local states. -/
private abbrev prods (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  Set.range (fun p : MState A × MState B ↦ (p.1.prod p.2).M)
private lemma compact_prod : IsCompact (prods A B) := by
  apply isCompact_range; apply Continuous.subtype_mk; apply continuous_matrix; intro i j
  change Continuous (fun p : MState A × MState B ↦ p.1.m i.1 j.1 * p.2.m i.2 j.2)
  exact ((MState.Continuous_Matrix.comp continuous_fst).matrix_elem _ _).mul
    ((MState.Continuous_Matrix.comp continuous_snd).matrix_elem _ _)
private lemma sep_hull (σ : MState (A × B)) : σ.IsSeparable ↔ σ.M ∈ convexHull ℝ (prods A B) := by
  classical
  constructor
  · rintro ⟨S, p, h⟩
    exact mem_convexHull_of_exists_fintype (s := prods A B)
      (fun i : S ↦ (p i : ℝ)) (fun i ↦ (i.val.1.prod i.val.2).M) (fun i ↦ (p i).2.1)
      p.normalized (fun i ↦ ⟨i.val, rfl⟩) h.symm
  · intro h; obtain ⟨α, inst, p, g, hp, hw, hg, hx⟩ := mem_convexHull_iff_exists_fintype.mp h
    -- The bundled separability predicate indexes distinct pairs; combine duplicate weights.
    choose f hf using hg
    let S := Finset.univ.image f; let w (j : S) := ∑ i, if f i = j.val then p i else 0
    have sw : ∑ j : S, w j = 1 := by
      unfold w; rw [Finset.sum_comm]; convert hw using 1; apply Finset.sum_congr rfl; intro i _
      let j : S := ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro k _ ne; simp [show f i ≠ k.val from fun e ↦ ne (Subtype.ext e.symm)]
      · simp
    refine ⟨S, ProbDistribution.mk' w (fun j ↦ Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> simp [hp i]) sw, ?_⟩
    change σ.M = ∑ j : S, w j • (j.val.1.prod j.val.2).M
    simp only [w, Finset.sum_smul]; rw [Finset.sum_comm, ← hx]
    apply Finset.sum_congr rfl; intro i _
    let j : S := ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rw [Finset.sum_eq_single j]; · simp [j, hf i]
    · intro k _ ne; simp [show f i ≠ k.val from fun e ↦ ne (Subtype.ext e.symm)]
    · simp
private lemma closest [Nonempty A] [Nonempty B] (ρ : MState (A × B)) :
    ∃ σ : MState (A × B), σ.IsSeparable ∧ ∀ τ : MState (A × B), τ.IsSeparable →
      (ρ.fidelity τ) ^ 2 ≤ (ρ.fidelity σ) ^ 2 := by
  have compact : IsCompact {σ : MState (A × B) | σ.IsSeparable} := by
    apply IsClosed.isCompact
    have eq : {σ : MState (A × B) | σ.IsSeparable} = MState.M ⁻¹' convexHull ℝ (prods A B) :=
      Set.ext fun σ ↦ sep_hull σ
    rw [eq]; exact (compact_hull compact_prod).isClosed.preimage MState.Continuous_HermitianMat
  have c : Continuous (fun σ : MState (A × B) ↦ (ρ.fidelity σ) ^ 2) := by
    have f : Continuous (fun X : HermitianMat (A × B) ℂ ↦ X.sqrt) :=
      HermitianMat.cfc_continuous Real.continuous_sqrt
    exact (HermitianMat.continuous_trace.comp (f.comp
      ((HermitianMat.continuous_conj_right _).comp MState.Continuous_HermitianMat))).pow 2
  obtain ⟨σ, hσ, hm⟩ := compact.exists_isMaxOn
    ⟨_, MState.IsSeparable_prod MState.uniform MState.uniform⟩ c.continuousOn
  exact ⟨σ, hσ, fun τ ht ↦ hm ht⟩


/-- Standard scalar product, conjugate-linear in the first argument. -/
private abbrev ip (x y : ι → ℂ) := star x ⬝ᵥ y
/-- Squared Euclidean length. -/
private abbrev mass (x : ι → ℂ) := ∑ i, ‖x i‖ ^ 2
private lemma ip_self (x : ι → ℂ) : ip x x = (mass x : ℂ) := by
  rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
  change (starRingEnd ℂ) _ * _ = _; rw [Complex.conj_mul']; push_cast; rfl
private lemma ip_unit (x : Ket ι) : ip x.vec x.vec = 1 := by
  rw [ip_self, show mass x.vec = 1 from x.normalized']; rfl
private lemma cauchy (x : Ket ι) (y : ι → ℂ) : ‖ip x.vec y‖ ^ 2 ≤ mass y := by
  let a := WithLp.toLp 2 x.vec; let b := WithLp.toLp 2 y
  have z := norm_inner_le_norm a b (𝕜 := ℂ)
  have na : ‖a‖ ^ 2 = 1 := by simpa [a, EuclideanSpace.norm_sq_eq] using x.normalized'
  have nb : ‖b‖ ^ 2 = mass y := by simp [b, mass, EuclideanSpace.norm_sq_eq]
  have e : inner ℂ a b = ip x.vec y := dotProduct_comm ..
  rw [e, show ‖a‖ = 1 by nlinarith [norm_nonneg a], one_mul] at z
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr z).trans_eq nb
private lemma split_col [Nonempty ι] (x : ι → ℂ) :
    ∃ ψ : Ket ι, x = (Real.sqrt (mass x) : ℂ) • ψ.vec := by
  classical
  by_cases z : ∃ i, x i ≠ 0
  · refine ⟨Ket.normalize x z, ?_⟩
    have pos : 0 < mass x := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) (by
      obtain ⟨i, hi⟩ := z
      exact ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩)
    funext i; change x i = (Real.sqrt (mass x) : ℂ) * (x i / (Real.sqrt (mass x) : ℂ))
    field_simp [show (Real.sqrt (mass x) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr pos).ne']
  · push Not at z; refine ⟨Ket.basis (Classical.choice inferInstance), ?_⟩
    simp [mass, funext z]; rfl
/-- **Largest squared Schmidt coefficient.** This is the largest eigenvalue of the reduction
to Alice of the pure joint state. It equals the greatest squared overlap with a pure product ket.

Source: A. Streltsov, H. Kampermann and D. Bruß, *Linking a distance measure of entanglement
to its convex roof*, New J. Phys. 12 (2010), 123004,
[DOI](https://doi.org/10.1088/1367-2630/12/12/123004),
read in [arXiv:1006.3077v2, (23)–(24), p. 3](https://arxiv.org/pdf/1006.3077v2#page=3) and
[the discussion following (68), p. 8](https://arxiv.org/pdf/1006.3077v2#page=8). -/
@[expose] public def largestSchmidtSq [Nonempty A] (ψ : Ket (A × B)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (MState.pure ψ).traceRight.Hermitian.eigenvalues
/-- Array of amplitudes in Alice–Bob order. -/
private abbrev mat (ψ : Ket (A × B)) : Matrix A B ℂ := of fun i j ↦ ψ (i, j)
private lemma reduced (ψ : Ket (A × B)) : (MState.pure ψ).traceRight.m = mat ψ * (mat ψ)ᴴ := by
  ext i j; change (∑ k, (MState.pure ψ).m (i, k) (j, k)) = _
  simp [mat, Matrix.mul_apply, conjTranspose_apply, MState.pure_apply, RCLike.star_def]
/-- Unnormalized conditional ket on Bob after contracting against a local ket on Alice. -/
private abbrev slice (ψ : Ket (A × B)) (a : Ket A) := star ((mat ψ)ᴴ *ᵥ a.vec)
omit [DecidableEq A] [DecidableEq B] in
private lemma product_ip (ψ : Ket (A × B)) (a : Ket A) (b : Ket B) :
    ip (a ⊗ᵠ b).vec ψ.vec = ip b.vec (slice ψ a) := by
  simp only [ip, dotProduct, Fintype.sum_prod_type, Ket.prod, Pi.star_apply, slice, Matrix.mulVec,
    mat, of_apply, conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _; simp only [Ket.apply]; ring
private lemma slice_mass (ψ : Ket (A × B)) (a : Ket A) :
    (mass (slice ψ a) : ℂ) = ip a.vec ((MState.pure ψ).traceRight.m *ᵥ a.vec) := by
  let M := mat ψ; have e : mass (slice ψ a) = mass (Mᴴ *ᵥ a.vec) := by simp [slice, mass, M]
  rw [e, ← ip_self, reduced]
  change star (Mᴴ *ᵥ a.vec) ⬝ᵥ (Mᴴ *ᵥ a.vec) = star a.vec ⬝ᵥ ((M * Mᴴ) *ᵥ a.vec)
  rw [star_mulVec, conjTranspose_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec (star _) M]
private lemma product_bound [Nonempty A] (ψ : Ket (A × B)) (a : Ket A) (b : Ket B) :
    ‖ip (a ⊗ᵠ b).vec ψ.vec‖ ^ 2 ≤ largestSchmidtSq ψ := by
  let ρ := (MState.pure ψ).traceRight; let t := largestSchmidtSq ψ
  have le := (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff ρ.Hermitian t).mp
    (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i))
  have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr le)).re_dotProduct_nonneg a.vec
  change 0 ≤ (ip a.vec ((t • 1 - ρ.m) *ᵥ a.vec)).re at h
  simp only [ip, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul] at h
  change 0 ≤ (t • ip a.vec a.vec - ip a.vec (ρ.m *ᵥ a.vec)).re at h; rw [ip_unit, ← slice_mass] at h
  rw [Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, Complex.ofReal_re,
    sub_nonneg] at h
  rw [product_ip]; exact (cauchy b _).trans h
private lemma top_expectation [Nonempty ι] [DecidableEq ι] (σ : MState ι) :
    ∃ a : Ket ι, ip a.vec (σ.m *ᵥ a.vec) =
      ((Finset.univ.sup' Finset.univ_nonempty σ.Hermitian.eigenvalues : ℝ) : ℂ) := by
  let h := σ.Hermitian
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h.eigenvalues
  let a : Ket ι := ⟨h.eigenvectorUnitary.val.col i,
    Matrix.unitaryGroup_row_norm h.eigenvectorUnitary i⟩
  have eg : σ.m *ᵥ a.vec = h.eigenvalues i • a.vec := h.mulVec_eigenvectorBasis i
  refine ⟨a, ?_⟩; rw [eg, ip, dotProduct_smul, show star a.vec ⬝ᵥ a.vec = 1 from ip_unit a]
  change h.eigenvalues i • (1 : ℂ) = ((Finset.univ.sup' Finset.univ_nonempty h.eigenvalues : ℝ) : ℂ)
  rw [hi]; simp [Complex.real_smul]
private lemma best_product [Nonempty A] [Nonempty B] (ψ : Ket (A × B)) :
    ∃ a : Ket A, ∃ b : Ket B, ip (a ⊗ᵠ b).vec ψ.vec = (Real.sqrt (largestSchmidtSq ψ) : ℂ) := by
  obtain ⟨a, ha⟩ := top_expectation (MState.pure ψ).traceRight
  change ip a.vec ((MState.pure ψ).traceRight.m *ᵥ a.vec) = (largestSchmidtSq ψ : ℂ) at ha
  have eq : mass (slice ψ a) = largestSchmidtSq ψ :=
    Complex.ofReal_injective ((slice_mass ψ a).trans ha)
  obtain ⟨b, hb⟩ := split_col (slice ψ a); refine ⟨a, b, ?_⟩
  rw [product_ip, hb, eq, ip, dotProduct_smul, show star b.vec ⬝ᵥ b.vec = 1 from ip_unit b,
    smul_eq_mul, mul_one]
private lemma schmidt_nn [Nonempty A] (ψ : Ket (A × B)) : 0 ≤ largestSchmidtSq ψ :=
  ((MState.pure ψ).traceRight.eigenvalue_nonneg (Classical.choice inferInstance)).trans
    (Finset.le_sup' _ (Finset.mem_univ _))
/-- Matrix of subnormalized ensemble columns. -/
private abbrev cols (p : κ → ℝ) (ψ : κ → Ket ι) : Matrix ι κ ℂ :=
  of fun a i ↦ (Real.sqrt (p i) : ℂ) * ψ i a
private lemma cols_gram [DecidableEq ι] (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (ψ : κ → Ket ι) :
    cols p ψ * (cols p ψ)ᴴ = ∑ i, p i • (MState.pure (ψ i)).m := by
  ext a b; simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply,
    conjTranspose_apply, of_apply, star_mul', Complex.real_smul, cols]
  apply Finset.sum_congr rfl; intro i _
  have sq := congrArg Complex.ofReal (Real.sq_sqrt (hp i)); push_cast at sq
  simp only [RCLike.star_def, Complex.conj_ofReal]
  linear_combination (ψ i a * (starRingEnd ℂ) (ψ i b)) * sq
private lemma gram_mix [DecidableEq ι] (E : PEnsemble ι κ) :
    cols (fun k ↦ (E.distr k : ℝ)) E.states * (cols (fun k ↦ (E.distr k : ℝ)) E.states)ᴴ =
      (mix (toMEnsemble E)).m := by
  rw [cols_gram _ (fun i ↦ (E.distr i).2.1), mix_of]; rfl
private lemma trace_cols (p q : κ → ℝ) (ψ φ : κ → Ket ι) :
    ((cols q φ)ᴴ * cols p ψ).trace =
      ∑ i, (Real.sqrt (q i) : ℂ) * Real.sqrt (p i) * ip (φ i).vec (ψ i).vec := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, cols, of_apply,
    star_mul', RCLike.star_def, Complex.conj_ofReal, ip, dotProduct, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; simp only [Ket.apply]; ring
private lemma product_mix (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (a : κ → Ket A) (b : κ → Ket B) :
    let E : PEnsemble (A × B) κ := ⟨fun i ↦ a i ⊗ᵠ b i, ProbDistribution.mk' p hp hs⟩
    (mix (toMEnsemble E)).IsSeparable := by
  intro E; apply (sep_hull _).2
  refine mem_convexHull_of_exists_fintype p
    (fun i ↦ ((MState.pure (a i)).prod (MState.pure (b i))).M) hp hs
    (fun i ↦ ⟨(MState.pure (a i), MState.pure (b i)), rfl⟩) ?_
  apply HermitianMat.ext; rw [MState.mat_M, mix_of, HermitianMat.mat_finset_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [HermitianMat.mat_smul, ← MState.pure_prod_pure]; rfl
private lemma normalize_cols [Nonempty ι] [DecidableEq ι] (ρ : MState ι) (X : Matrix ι κ ℂ)
    (hx : X * Xᴴ = ρ.m) :
    ∃ E : PEnsemble ι κ, mix (toMEnsemble E) = ρ ∧ cols (fun k ↦ (E.distr k : ℝ)) E.states = X := by
  let p k := mass (X.col k); choose ψ eq using fun k ↦ split_col (X.col k)
  have hp k : 0 ≤ p k := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have e : X = cols p ψ := by ext a i; exact congrFun (eq i) a
  have g := cols_gram p hp ψ; rw [← e, hx] at g
  have sum := congrArg (fun Z : Matrix ι ι ℂ ↦ Z.trace.re) g
  simp only [trace_sum, Complex.re_sum, trace_smul, MState.tr', Complex.real_smul, mul_one,
    Complex.ofReal_re, Complex.one_re] at sum
  let E : PEnsemble ι κ := ⟨ψ, ProbDistribution.mk' p hp sum.symm⟩
  exact ⟨E, MState.ext_m ((mix_of _).trans g.symm), e.symm⟩


/-- Expected largest squared Schmidt coefficient of a finite pure-state ensemble. -/
private abbrev mean [Nonempty A] (E : PEnsemble (A × B) κ) :=
  ∑ i, (E.distr i : ℝ) * largestSchmidtSq (E.states i)
private lemma realize_lower [Nonempty A] [Nonempty B] (ρ : MState (A × B)) (E : PEnsemble (A × B) κ)
    (mixing : mix (toMEnsemble E) = ρ) :
    ∃ σ : MState (A × B), σ.IsSeparable ∧ mean E ≤ (ρ.fidelity σ) ^ 2 := by
  classical
  let p (i : κ) : ℝ := E.distr i; let ψ := E.states; let s i := largestSchmidtSq (ψ i)
  let T := mean E
  have pos (i) : 0 ≤ p i := (E.distr i).2.1; have nn (i) : 0 ≤ s i := schmidt_nn _
  have tn : 0 ≤ T := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (pos i) (nn i))
  by_cases z : T = 0
  · refine ⟨MState.uniform.prod (MState.uniform : MState B), MState.IsSeparable_prod _ _, ?_⟩
    change T ≤ _; rw [z]; exact sq_nonneg _
  have tp : 0 < T := lt_of_le_of_ne tn (Ne.symm z)
  -- Equal priors on the two ensembles would generally give a smaller squared overlap.
  let q (i : κ) := p i * s i / T
  have hq (i) : 0 ≤ q i := div_nonneg (mul_nonneg (pos i) (nn i)) tn
  have qs : ∑ i, q i = 1 := by dsimp only [q]; rw [← Finset.sum_div]; exact div_self z
  choose a b good using fun i ↦ best_product (ψ i)
  let φ (i) := a i ⊗ᵠ b i
  let Y : PEnsemble (A × B) κ := ⟨φ, ProbDistribution.mk' q hq qs⟩
  let σ := mix (toMEnsemble Y)
  have sep : σ.IsSeparable := product_mix q hq qs a b
  have e (i) : Real.sqrt (q i) * Real.sqrt (p i) * Real.sqrt (s i) = p i * s i / Real.sqrt T := by
    rw [show Real.sqrt (q i) = Real.sqrt (p i) * Real.sqrt (s i) / Real.sqrt T by
      dsimp only [q]
      rw [Real.sqrt_div (mul_nonneg (pos i) (nn i)), Real.sqrt_mul (pos i)]]
    field_simp [show Real.sqrt T ≠ 0 from (Real.sqrt_pos.mpr tp).ne']
    nlinarith [Real.sq_sqrt (pos i), Real.sq_sqrt (nn i),
      congrArg (fun t ↦ t * (Real.sqrt (s i)) ^ 2) (Real.sq_sqrt (pos i)),
      congrArg (fun t ↦ p i * t) (Real.sq_sqrt (nn i))]
  have tr : ((cols q φ)ᴴ * cols p ψ).trace = (Real.sqrt T : ℂ) := by
    rw [trace_cols]
    change (∑ i, (Real.sqrt (q i) : ℂ) * Real.sqrt (p i) * ip (a i ⊗ᵠ b i).vec (ψ i).vec) = _
    simp_rw [good]
    have er : ∑ i, Real.sqrt (q i) * Real.sqrt (p i) * Real.sqrt (s i) = Real.sqrt T := by
      simp_rw [e]; rw [← Finset.sum_div]
      change T / Real.sqrt T = Real.sqrt T
      rw [div_eq_iff (Real.sqrt_pos.mpr tp).ne', Real.mul_self_sqrt tn]
    exact_mod_cast er
  have gσ : cols q φ * (cols q φ)ᴴ = σ.m := gram_mix Y
  have gρ : cols p ψ * (cols p ψ)ᴴ = ρ.m := (gram_mix E).trans (congrArg MState.m mixing)
  have le := overlap_le σ ρ _ _ gσ gρ
  rw [tr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    MState.fidelity_symm σ ρ] at le
  refine ⟨σ, sep, ?_⟩; have h := (sq_le_sq₀ (Real.sqrt_nonneg T) (ρ.fidelity_ge_zero σ)).mpr le
  rwa [Real.sq_sqrt tn] at h

-- Compare any ensemble and any pure-product ensemble with the same label space.
private lemma sum_bound [Nonempty A] (p q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (qs : ∑ i, q i = 1)
    (ψ φ : κ → Ket (A × B)) (prod : ∀ i, (φ i).IsProd) :
    ‖((cols q φ)ᴴ * cols p ψ).trace‖ ^ 2 ≤ ∑ i, p i * largestSchmidtSq (ψ i) := by
  let v i := p i * largestSchmidtSq (ψ i); have hn i : 0 ≤ v i := mul_nonneg (hp i) (schmidt_nn _)
  have term (i) : ‖(Real.sqrt (q i) : ℂ) * Real.sqrt (p i) * ip (φ i).vec (ψ i).vec‖ ≤
      Real.sqrt (q i) * Real.sqrt (v i) := by
    obtain ⟨a, b, h⟩ := prod i; have bd := Real.le_sqrt_of_sq_le (product_bound (ψ i) a b)
    simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), v, Real.sqrt_mul (hp i)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bd (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun i _ ↦ term i))
  have cs := Real.sum_sqrt_mul_sqrt_le Finset.univ hq hn; rw [qs, Real.sqrt_one, one_mul] at cs
  rw [trace_cols]
  exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg (fun i _ ↦ hn i))).mp (h.trans cs)
private lemma realize_upper [Nonempty A] [Nonempty B] (ρ σ : MState (A × B)) (sep : σ.IsSeparable) :
    ∃ (n : ℕ) (E : PEnsemble (A × B) (Fin n)), mix (toMEnsemble E) = ρ ∧
      (ρ.fidelity σ) ^ 2 ≤ mean E := by
  classical
  obtain ⟨m, F, _, hm, prod⟩ := MState.IsSeparable.exists_pEnsemble_isProd sep
  let D := A × B; let Y := cols (fun i ↦ (F.distr i : ℝ)) F.states
  have hy : Y * Yᴴ = σ.m := (gram_mix F).trans (congrArg MState.m hm)
  -- Normalize the columns of the factor that attains fidelity with this product ensemble.
  obtain ⟨X, hx, opt⟩ := fixed_factor ρ σ Y hy
  obtain ⟨E, he, hcols⟩ := normalize_cols ρ X hx
  let q : D ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 0) (fun i ↦ (F.distr i : ℝ))
  let b : Ket (A × B) := (Ket.basis (Classical.choice inferInstance : A)).prod
    (Ket.basis (Classical.choice inferInstance : B))
  let φ : D ⊕ Fin m → Ket (A × B) := Sum.elim (fun _ ↦ b) F.states
  have hq (i) : 0 ≤ q i := by cases i with | inl _ => exact le_rfl | inr j => exact (F.distr j).2.1
  have qs : ∑ i, q i = 1 := by simp [q, Fintype.sum_sum_type]
  have pr (i) : (φ i).IsProd := by
    cases i with
    | inl j => exact Ket.IsProd_prod _ _
    | inr j => exact prod j
  have ep : cols q φ = pad Y := by ext a i; cases i <;> simp [cols, pad, q, φ, Y]
  have z := sum_bound (fun i ↦ (E.distr i : ℝ)) q (fun i ↦ (E.distr i).2.1) hq qs E.states φ pr
  rw [hcols, ep] at z
  have eq : ‖((pad Y)ᴴ * X).trace‖ = ρ.fidelity σ := by
    rw [← opt, ← norm_star ((Xᴴ * pad Y).trace), ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  rw [eq] at z
  let f := Fintype.equivFin (D ⊕ Fin m); let G := congrPEnsemble f E
  refine ⟨_, G, (mix_congrPEnsemble_eq_mix f E).trans he, ?_⟩
  have reidx : mean G = mean E := by
    change (∑ j : Fin _, (E.distr (f.symm j) : ℝ) * largestSchmidtSq (E.states (f.symm j))) = _
    exact Equiv.sum_comp f.symm (fun i ↦ (E.distr i : ℝ) * largestSchmidtSq (E.states i))
  rw [reidx]; exact z

/-- **Bipartite fidelity of separability.** The greatest squared fidelity between $\rho$ and a
separable density state equals the greatest ensemble average of the largest squared Schmidt
coefficient. Both are attained. The ensembles are finite decompositions into normalized pure
kets. For each component the squared Schmidt coefficient is the greatest eigenvalue of its
reduced state on Alice. The fidelity on the separable side is the square of PhysLib's root
fidelity, $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2$.

Source: A. Streltsov, H. Kampermann and D. Bruß, *Linking a distance measure of entanglement
to its convex roof*, New J. Phys. 12 (2010), 123004,
[DOI](https://doi.org/10.1088/1367-2630/12/12/123004),
read in arXiv:1006.3077v2,
[(16), Thm. 1 (17), (18)–(26), p. 3](https://arxiv.org/pdf/1006.3077v2#page=3)
and [(27), p. 4](https://arxiv.org/pdf/1006.3077v2#page=4). This is the bipartite case. -/
public theorem exists_common_maximum [Nonempty A] [Nonempty B] (ρ : MState (A × B)) :
    ∃ t : ℝ, IsGreatest {s | ∃ σ : MState (A × B), σ.IsSeparable ∧ s = (ρ.fidelity σ) ^ 2} t ∧
      IsGreatest {s | ∃ (n : ℕ) (E : PEnsemble (A × B) (Fin n)), mix (toMEnsemble E) = ρ ∧
        s = ∑ i, (E.distr i : ℝ) * largestSchmidtSq (E.states i)} t := by
  obtain ⟨σ, hs, hm⟩ := closest ρ
  obtain ⟨n, E, he, up⟩ := realize_upper ρ σ hs
  have bound {k : ℕ} (G : PEnsemble (A × B) (Fin k)) (hG : mix (toMEnsemble G) = ρ) :
      mean G ≤ (ρ.fidelity σ) ^ 2 := by
    obtain ⟨τ, ht, le⟩ := realize_lower ρ G hG; exact le.trans (hm τ ht)
  refine ⟨_, ⟨⟨σ, hs, rfl⟩, ?_⟩, ⟨⟨n, E, he, (le_antisymm up (bound E he))⟩, ?_⟩⟩
  · rintro _ ⟨τ, ht, rfl⟩; exact hm τ ht
  · rintro _ ⟨k, G, hg, rfl⟩; exact bound G hg

end PhyslibExt.QuantumInfo.SeparableFidelity
