/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.Matrix
import MathlibExt.LinearAlgebra.Eigenspace.CommonEigenvector
import Mathlib.Tactic.Module

/-!
# Unitary block form of matrices with normal square

A complex matrix whose square is normal has an orthonormal basis of scalar blocks and
upper-triangular two-dimensional blocks with opposite diagonal entries.

The proof splits off reducing lines and planes. Write $S=A^*$. Fuglede’s theorem makes $A$,
$AS+SA$ and $S^2$ commute. A common unit eigenvector $u$ generates a reducing space spanned
by $u$ and $Su$; orthogonalizing the second vector gives the positive superdiagonal. Repeat
on the orthogonal complement. Conversely, the square of each block is scalar.

## Main result

* `Matrix.isStarNormal_sq_iff_unitary_blockForm`: the existence criterion, not uniqueness.
-/

public section

open Matrix Module Submodule
open scoped InnerProductSpace ComplexConjugate

namespace Matrix

/-- Parameters of one block for a complex matrix with normal square. A scalar is arbitrary;
a two-dimensional block has diagonal entries $\mu,-\mu$ and a strictly positive real
superdiagonal $r$. This existence form does not distinguish $\mu$ from $-\mu$ canonically.

Source: Futorny–Horn–Sergeichuk, *Classification of squared normal operators on unitary and
Euclidean spaces*, J. Math. Sci. 155 (2008), no. 6, 950–955,
[DOI](https://doi.org/10.1007/s10958-008-9252-7); read in
[arXiv:0710.0954v1](https://arxiv.org/pdf/0710.0954v1#page=2), Theorem 1(a), p. 2, without the
choice of sign for uniqueness. -/
inductive NormalSquareBlock where
  | scalar (z : ℂ)
  | plane (z : ℂ) (r : {r : ℝ // 0 < r})

/-- **Size of a normal-square block.** A complex scalar block has size one, and a triangular
plane block has size two. This is the index size for the complex form (1) in
Futorny–Horn–Sergeichuk, [DOI](https://doi.org/10.1007/s10958-008-9252-7), read in
[arXiv:0710.0954v1](https://arxiv.org/pdf/0710.0954v1#page=2), Theorem 1(a), p. 2. -/
@[expose] def NormalSquareBlock.size : NormalSquareBlock → ℕ
  | .scalar _ => 1
  | .plane _ _ => 2

/-- **Matrix of a normal-square block.** A scalar parameter gives the complex matrix $[z]$.
A plane parameter gives the complex upper triangular matrix with diagonal $z,-z$ and positive
real superdiagonal $r$.

Source: Futorny–Horn–Sergeichuk, J. Math. Sci. 155 (2008), no. 6, 950–955,
[DOI](https://doi.org/10.1007/s10958-008-9252-7); read in
[arXiv:0710.0954v1](https://arxiv.org/pdf/0710.0954v1#page=2), Theorem 1(a), p. 2, form (1).
Here the complex diagonal parameter of a plane is not normalized by its argument. -/
@[expose] def NormalSquareBlock.matrix (s : NormalSquareBlock) :
    Matrix (Fin s.size) (Fin s.size) ℂ :=
  match s with
  | .scalar z => !![z]
  | .plane z r => !![z, (r.val : ℂ); 0, -z]

namespace NormalSquareProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private abbrev Op (E : Type*) [AddCommGroup E] [Module ℂ E] := Module.End ℂ E
private abbrev Inv (A : Op E) (U : Submodule ℂ E) := ∀ x ∈ U, A x ∈ U
private abbrev Acts (A : Op E) (s : NormalSquareBlock) (v : Fin s.size → E) :=
  ∀ j, A (v j) = ∑ i, s.matrix i j • v i
private abbrev Packet (A : Op E) (W : Submodule ℂ E) :=
  ∃ (s : NormalSquareBlock) (v : Fin s.size → E), Orthonormal ℂ v ∧
    span ℂ (Set.range v) = W ∧ Acts A s v

private theorem joint {A S : Op E} (h1 : Commute (A * A) S) (h2 : Commute (S * S) A)
    {U : Submodule ℂ E} (hn : U ≠ ⊥) (ha : Inv A U) (hs : Inv S U) :
    ∃ (u : E) (z c d : ℂ), u ∈ U ∧ ‖u‖ = 1 ∧ A u = z • u ∧
      A (S u) + S (A u) = c • u ∧ S (S u) = d • u := by
  let J := A * S+S * A
  have ja : Commute J A := by
    change (A * S+S * A)*A = A*(A * S+S * A)
    have e := h1.eq
    calc _ = A * S * A + S*(A * A) := by simp only [add_mul, mul_assoc]
         _ = _ := by rw [← e]; simp only [mul_add, mul_assoc, add_comm]
  have js : Commute J S := by
    change (A * S+S * A)*S = S*(A * S+S * A)
    have e := h2.eq
    calc _ = A*(S * S) + S * A * S := by simp only [add_mul, mul_assoc]
         _ = _ := by rw [← e]; simp only [mul_add, mul_assoc, add_comm]
  let a := A.restrict ha
  let j := J.restrict (fun x hx ↦ U.add_mem (ha _ (hs _ hx)) (hs _ (ha _ hx)) : Inv J U)
  let t := (S * S).restrict (fun x hx ↦ hs _ (hs _ hx) : Inv (S * S) U)
  have lift_comm {X Y : Op E} {hx : Inv X U} {hy : Inv Y U} (h : Commute X Y) :
      Commute (X.restrict hx) (Y.restrict hy) := by
    apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun h.eq v.val
  have aj : Commute a j := lift_comm ja.symm
  have at' : Commute a t := lift_comm h2.symm
  have jt : Commute j t := lift_comm (js.mul_right js)
  let F : Fin 3 → Op U := ![a, j, t]
  have pair (i k : Fin 3) : Commute (F i) (F k) := by
    fin_cases i <;> fin_cases k <;> first
      | exact Commute.refl _
      | exact aj
      | exact aj.symm
      | exact at'
      | exact at'.symm
      | exact jt
      | exact jt.symm
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨χ, v, hv, he⟩ := Module.End.exists_common_eigenvector_of_commute F pair
  let m : ℂ := (‖v.val‖ : ℂ)⁻¹
  have hv0 : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have e0 : A v.val = χ 0 • v.val := congrArg Subtype.val (he 0)
  have e1 : A (S v.val) + S (A v.val) = χ 1 • v.val := congrArg Subtype.val (he 1)
  have e2 : S (S v.val) = χ 2 • v.val := congrArg Subtype.val (he 2)
  exact ⟨m • v.val, χ 0, χ 1, χ 2, U.smul_mem _ v.property, norm_smul_inv_norm hv0,
    by rw [map_smul, e0, smul_comm],
    by simp only [map_smul, ← smul_add, e1, smul_comm m], by simp only [map_smul, e2, smul_comm m]⟩

private theorem packet {A : Op E} (h1 : Commute (A * A) A.adjoint)
    (h2 : Commute (A.adjoint * A.adjoint) A) {U : Submodule ℂ E} (hn : U ≠ ⊥)
    (ha : Inv A U) (hs : Inv A.adjoint U) :
    ∃ W ≤ U, W ≠ ⊥ ∧ Inv A W ∧ Inv A.adjoint W ∧ Packet A W := by
  let S := A.adjoint
  obtain ⟨u, z, c, d, hu, hu1, hA, hJ, hD⟩ := joint h1 h2 hn ha hs
  have unit : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu1]; norm_num
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu1
  let w := S u - (conj z) • u
  have su : S u = w + (conj z) • u := by simp [w]
  have orth : ⟪u, w⟫_ℂ = 0 := by
    simp only [w, S, inner_sub_right, LinearMap.adjoint_inner_right, hA, inner_smul_left,
      inner_smul_right, unit, mul_one, sub_self]
  have aw : A w = (c-z*(conj z)-(conj z)*z) • u - z • w := by
    have asu : A (S u) = c • u - z • S u := by
      apply eq_sub_of_add_eq; simpa only [hA, map_smul] using hJ
    dsimp only [w]; rw [map_sub, map_smul, hA, asu]; module
  have sw : S w = d • u - (conj z) • S u := by
    dsimp only [w]; rw [map_sub, map_smul]; exact congrArg (· - _) hD
  by_cases hw : w = 0
  · let v : Fin 1 → E := fun _ ↦ u
    let W := ℂ ∙ u
    have hmem := Submodule.mem_span_singleton_self (R := ℂ) u
    have inv {T : Op E} {a : ℂ} (h : T u = a • u) : Inv T W := by
      intro y hy; obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, h]; exact W.smul_mem _ (W.smul_mem _ hmem)
    refine ⟨W, span_le.mpr (Set.singleton_subset_iff.mpr hu),
      fun h ↦ hu0 (show u ∈ (⊥ : Submodule ℂ E) from h ▸ hmem),
      inv hA, inv (by simpa [hw] using su), .scalar z, v, ?_, ?_, ?_⟩
    · change Orthonormal ℂ (fun _ : Fin 1 ↦ u)
      rw [orthonormal_iff_ite]; intro i j; simp [hu1, Subsingleton.elim i j]
    · change span ℂ (Set.range (fun _ : Fin 1 ↦ u)) = ℂ ∙ u
      rw [Set.range_const]
    · change ∀ j : Fin 1, A (v j) = ∑ i : Fin 1, !![z] i j • v i
      intro j; fin_cases j; simpa [v, Fin.sum_univ_one] using hA
  · let r := ‖w‖
    have hr : 0 < r := norm_pos_iff.mpr hw
    let v := ((r : ℂ)⁻¹) • w
    have vnorm : ‖v‖ = 1 := norm_smul_inv_norm hw
    have uv : ⟪u, v⟫_ℂ = 0 := by simp [v, inner_smul_right, orth]
    have wv : (r : ℂ) • v = w := by simp [v, smul_smul, hr.ne']
    have coef : c-z*conj z-conj z*z = (r : ℂ)^2 := by
      have e := congrArg (fun t ↦ ⟪u, t⟫_ℂ) aw
      change ⟪u, A w⟫_ℂ = _ at e
      rw [← LinearMap.adjoint_inner_left] at e
      change ⟪S u, w⟫_ℂ = _ at e
      simp only [su, inner_add_left, inner_smul_left, orth, mul_zero, add_zero, inner_sub_right,
        inner_smul_right, unit, mul_one, sub_zero] at e
      exact e.symm.trans (inner_self_eq_norm_sq_to_K w)
    have av : A v = (r : ℂ) • u + (-z) • v := by
      change A ((r : ℂ)⁻¹ • w) = _; rw [map_smul, aw, coef]
      simp only [v, smul_sub, smul_smul]
      have ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have e : (r : ℂ)⁻¹ * (r : ℂ)^2 = r := by field_simp
      rw [e]; module
    let W := span ℂ {u, v}
    have uW : u ∈ W := subset_span (Set.mem_insert _ _)
    have vW : v ∈ W := subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have sW : S u ∈ W := su ▸ W.add_mem (wv ▸ W.smul_mem _ vW) (W.smul_mem _ uW)
    have invariant {T : Op E} (h0 : T u ∈ W) (h1 : T v ∈ W) : Inv T W := by
      intro y hy; apply (show W ≤ W.comap T from ?_) hy
      apply span_le.mpr; rintro x (rfl | rfl) <;> assumption
    have on : Orthonormal ℂ (![u, v] : Fin 2 → E) := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
        simp [uv, inner_eq_zero_symm.mp uv, inner_self_eq_norm_sq_to_K, hu1, vnorm]
    refine ⟨W, span_le.mpr ?_, fun he ↦ hu0 (show u ∈ (⊥ : Submodule ℂ E) from he ▸ uW),
      invariant (hA ▸ W.smul_mem _ uW) (av ▸ W.add_mem (W.smul_mem _ uW) (W.smul_mem _ vW)),
      invariant sW (by change S (_ • w) ∈ W; rw [map_smul, sw];
                       exact W.smul_mem _ (W.sub_mem (W.smul_mem _ uW) (W.smul_mem _ sW))),
      .plane z ⟨r, hr⟩, ![u, v], on, ?_, ?_⟩
    · rintro t (rfl | rfl)
      · exact hu
      · exact U.smul_mem _ (U.sub_mem (hs u hu) (U.smul_mem _ hu))
    · change span ℂ (Set.range (![u, v] : Fin 2 → E)) = span ℂ {u, v}
      simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    · change ∀ j : Fin 2, A (![u, v] j) = ∑ i : Fin 2, !![z, (r : ℂ);0, -z] i j • ![u, v] i
      intro j; fin_cases j <;> simp [Fin.sum_univ_two, hA, av]

private theorem decompose (A : Op E) (h1 : Commute (A * A) A.adjoint)
    (h2 : Commute (A.adjoint * A.adjoint) A) (U : Submodule ℂ E) (ha : Inv A U)
    (hs : Inv A.adjoint U) : ∃ (k : ℕ) (W : Fin k → Submodule ℂ E),
      Pairwise (fun i j ↦ W i ⟂ W j) ∧ (⨆ i, W i) = U ∧ ∀ i, Packet A (W i) := by
  classical
  generalize hdim : finrank ℂ U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hz : U = ⊥
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by rw [hz]; exact iSup_of_empty _, fun i ↦ i.elim0⟩
    obtain ⟨L, hLU, hL, la, ls, block⟩ := packet h1 h2 hz ha hs
    have aC : Inv A (Lᗮ ⊓ U) := by
      rintro x ⟨hx, hU⟩; refine ⟨(L.mem_orthogonal _).mpr fun y hy ↦ ?_, ha x hU⟩
      rw [← LinearMap.adjoint_inner_left]; exact (L.mem_orthogonal _).mp hx _ (ls _ hy)
    have sC : Inv A.adjoint (Lᗮ ⊓ U) := by
      rintro x ⟨hx, hU⟩; refine ⟨(L.mem_orthogonal _).mpr fun y hy ↦ ?_, hs x hU⟩
      rw [LinearMap.adjoint_inner_right]; exact (L.mem_orthogonal _).mp hx _ (la _ hy)
    have hr := finrank_add_inf_finrank_orthogonal hLU
    have hp : 0 < finrank ℂ L := Nat.pos_of_ne_zero fun h ↦ hL (Submodule.finrank_eq_zero.mp h)
    obtain ⟨k, W, hW, hsp, hb⟩ := ih (finrank ℂ ↥(Lᗮ ⊓ U)) (by omega) _ aC sC rfl
    refine ⟨k+1, Fin.cons L W, ?_, ?_, fun i ↦ Fin.cases block hb i⟩
    · have le (j) : W j ≤ Lᗮ := (le_iSup W j).trans (hsp.le.trans inf_le_left)
      intro i j hne; cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hne rfl).elim
      · exact (isOrtho_orthogonal_right L).mono_right (le _)
      · exact ((isOrtho_orthogonal_right L).mono_right (le _)).symm
      · exact hW (fun he ↦ hne (congrArg Fin.succ he))
    · have eq : (⨆ i, Fin.cons L W i) = L ⊔ ⨆ i, W i := by
        apply le_antisymm
        · exact iSup_le fun i ↦ Fin.cases le_sup_left (fun j ↦ (le_iSup W j).trans le_sup_right) i
        · exact sup_le (le_iSup_of_le 0 le_rfl) (iSup_le fun j ↦ le_iSup_of_le j.succ le_rfl)
      rw [eq, hsp]; exact sup_orthogonal_inf_of_hasOrthogonalProjection hLU

private theorem block_basis (A : Op E) (h1 : Commute (A * A) A.adjoint)
    (h2 : Commute (A.adjoint * A.adjoint) A) : ∃ (k : ℕ) (s : Fin k → NormalSquareBlock)
      (b : OrthonormalBasis (Σ i, Fin (s i).size) ℂ E),
      LinearMap.toMatrix b.toBasis b.toBasis A = blockDiagonal' fun i ↦ (s i).matrix := by
  classical
  obtain ⟨k, W, orth, total, parts⟩ := decompose A h1 h2 ⊤ (fun _ _ ↦ mem_top) (fun _ _ ↦ mem_top)
  choose s v on sp act using parts
  let z (ij : Σ i, Fin (s i).size) := v ij.1 ij.2
  have inside (i j) : v i j ∈ W i := sp i ▸ subset_span ⟨j, rfl⟩
  have hz : Orthonormal ℂ z := by
    rw [orthonormal_iff_ite]; rintro ⟨i, a⟩ ⟨j, b⟩; by_cases e : i = j
    · subst j; simpa [z] using (orthonormal_iff_ite.mp (on i) a b)
    · have ne : (⟨i, a⟩ : Σ i, Fin (s i).size) ≠ ⟨j, b⟩ := fun eq ↦ e (congrArg Sigma.fst eq)
      simp only [ite_eq_right ne]; exact (orth e).inner_eq (inside i a) (inside j b)
  have top : ⊤ ≤ span ℂ (Set.range z) := by
    rw [← total]; apply iSup_le; intro i; rw [← sp i]; apply span_mono
    rintro _ ⟨j, rfl⟩; exact ⟨⟨i, j⟩, rfl⟩
  let b := OrthonormalBasis.mk hz top
  have bb (i j) : b.toBasis ⟨i, j⟩ = v i j := congrFun (OrthonormalBasis.coe_mk hz top) ⟨i, j⟩
  refine ⟨k, s, b, ?_⟩
  apply Matrix.ext; rintro ⟨i, a⟩ ⟨j, c⟩
  rw [LinearMap.toMatrix_apply, bb, act j c]; simp_rw [← bb, map_sum, map_smul, b.toBasis.repr_self]
  by_cases he : i = j
  · subst j; simp [blockDiagonal'_apply_eq, Finsupp.single_apply]
  · simp [blockDiagonal'_apply, he]

private theorem square_block (s : NormalSquareBlock) : ∃ z : ℂ, s.matrix ^ 2 = z • 1 := by
  cases s with
  | scalar z =>
    have h : (!![z] : Matrix (Fin 1) (Fin 1) ℂ)^2 = z^2 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [sq (!![z] : Matrix (Fin 1) (Fin 1) ℂ)]; apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]; fin_cases i; fin_cases j; simp [sq]
    exact ⟨_, h⟩
  | plane z r =>
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![z, (r.val : ℂ);0, -z]
    have h : B^2 = z^2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [sq B]; apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
        simp [B, sq, Fin.sum_univ_two, mul_comm]
    exact ⟨_, h⟩

private theorem normal_blocks {k n : ℕ} (s : Fin k → NormalSquareBlock)
    (e : (Σ i, Fin (s i).size) ≃ Fin n) :
    IsStarNormal ((reindex e e (blockDiagonal' fun i ↦ (s i).matrix)) ^ 2) := by
  classical
  choose z hz using fun i ↦ square_block (s i)
  let D := blockDiagonal' fun i ↦ (s i).matrix
  have diagonal_sq : D^2 = diagonal (fun a : Σ i, Fin (s i).size ↦ z a.1) := by
    change (blockDiagonal' _)^2 = _; rw [sq, ← blockDiagonal'_mul]; simp_rw [← sq, hz]
    apply Matrix.ext; rintro ⟨i, a⟩ ⟨j, b⟩; by_cases h : i=j
    · subst j; simp [blockDiagonal'_apply_eq, diagonal_apply, Matrix.one_apply]
    · simp [blockDiagonal'_apply, h]
  change IsStarNormal ((reindexAlgEquiv ℂ ℂ e D)^2)
  rw [← map_pow, diagonal_sq, coe_reindexAlgEquiv, reindex_apply, submatrix_diagonal_equiv]
  rw [isStarNormal_iff]; simp [star_eq_conjTranspose, diagonal_mul_diagonal, Commute, SemiconjBy,
    mul_comm]

end NormalSquareProof

open scoped Matrix.Norms.L2Operator in
open NormalSquareProof in
/-- **Complex matrices with normal square.** A complex square matrix $A$ has normal square if
and only if a unitary change of basis makes $A$ a direct sum of scalar blocks and blocks
$\begin{pmatrix}\mu&r\\0&-\mu\end{pmatrix}$ with $\mu\in\mathbb C$ and real $r>0$. The case
$\mu=0$ is a nonzero square-zero block. The index bijection orders all the block coordinates.

Source: V. Futorny, R. A. Horn and V. V. Sergeichuk, *Classification of squared normal operators
on unitary and Euclidean spaces*, J. Math. Sci. 155 (2008), no. 6, 950–955,
[DOI](https://doi.org/10.1007/s10958-008-9252-7); read in
[arXiv:0710.0954v1](https://arxiv.org/pdf/0710.0954v1#page=2), Theorem 1(a), p. 2, which they
attribute to R. A. Horn and V. V. Sergeichuk (their [2]; not read). The source
chooses $0\le\arg\mu<\pi$ for the two-dimensional blocks and obtains uniqueness up to permutation.
Here only existence is asserted and either sign of $\mu$ is allowed. -/
theorem isStarNormal_sq_iff_unitary_blockForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsStarNormal (A ^ 2) ↔ ∃ (k : ℕ) (s : Fin k → NormalSquareBlock)
      (e : (Σ i, Fin (s i).size) ≃ Fin n) (U : unitaryGroup (Fin n) ℂ),
      A = Unitary.conjStarAlgAut ℂ _ U (reindex e e (blockDiagonal' fun i ↦ (s i).matrix)) := by
  classical
  constructor
  · intro h
    have h2 := h.commute_star_right (Commute.self_pow A 2)
    let H := EuclideanSpace ℂ (Fin n)
    let std := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    let φ : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ H := toLinAlgEquiv std
    have hadj : φ (star A) = (φ A).adjoint := A.toLin_conjTranspose _ _
    have h2' : Commute (star A * star A) A := by simpa only [sq, star_mul] using h2.symm
    have h1' : Commute (A * A) (star A) := by simpa only [star_mul, star_star] using h2'.star_star
    obtain ⟨k, s, b, eq⟩ := block_basis (φ A) (by simpa only [map_mul, hadj] using h1'.map φ)
      (by simpa only [map_mul, hadj] using h2'.map φ)
    let e := b.toBasis.indexEquiv std
    let f := b.reindex e
    let U : unitaryGroup (Fin n) ℂ := ⟨std.toMatrix f.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary f⟩
    have mat : LinearMap.toMatrix f.toBasis f.toBasis (φ A) =
        reindex e e (blockDiagonal' fun i ↦ (s i).matrix) := by
      rw [← eq]; apply Matrix.ext; intro i j
      simp [f, LinearMap.toMatrix_apply, OrthonormalBasis.reindex_toBasis, reindex_apply]
    have inv : (star U).val = f.toBasis.toMatrix std := by
      apply (Unitary.toUnits U).isUnit.mul_left_cancel
      change U.val * (star U).val = std.toMatrix f.toBasis * f.toBasis.toMatrix std
      rw [Unitary.coe_mul_star_self, Basis.toMatrix_mul_toMatrix_flip]
    refine ⟨k, s, e, U, ?_⟩
    rw [Unitary.conjStarAlgAut_apply, ← mat]
    change A = std.toMatrix f.toBasis * _ * (star U).val
    rw [inv, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact (LinearMap.toMatrix_toLin std std A).symm
  · rintro ⟨k, s, e, U, rfl⟩
    rw [← map_pow, isStarNormal_iff]; simp only [← map_star]
    exact ((normal_blocks s e).star_comm_self).map _

end Matrix
