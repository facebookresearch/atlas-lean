/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal submatrices avoiding two eigenvalues

Rank-nullity controls how much of any one eigenspace can disappear on deletion. For a matrix
with two spanning eigenspaces this bounds the retained size by the smaller multiplicity. A
real symmetric construction attains the bound for every pair of multiplicities.
-/

namespace Matrix.PrincipalDeletion

open Module LinearMap

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private abbrev E (A : Matrix ι ι K) (t : K) := End.eigenspace A.toLin' t
private noncomputable abbrev mult (A : Matrix ι ι K) (t : K) := finrank K (E A t)

private theorem shifted (A : Matrix ι ι K) (t : K) :
    (A - t • (1 : Matrix ι ι K)).rank + mult A t = Fintype.card ι := by
  have h := (A.toLin' - t • (1 : End K (ι → K))).finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  rw [mult, E, End.eigenspace_def]; convert h using 2
  change finrank K (LinearMap.range (toLin' (A - t • 1))) = _
  apply congrArg (fun T : End K (ι → K) => finrank K T.range)
  rw [map_sub, map_smul, toLin'_one]; rfl

private theorem delete (A : Matrix ι ι K) (e : κ ↪ ι) (t : K) :
    mult A t ≤ mult (A.submatrix e e) t + (Fintype.card ι - Fintype.card κ) := by
  have h := (A - t • (1 : Matrix ι ι K)).rank_submatrix_le e e
  have he : (A - t • (1 : Matrix ι ι K)).submatrix e e = A.submatrix e e - t • 1 := by
    simp only [submatrix_sub, Pi.sub_apply, submatrix_smul, Pi.smul_apply, submatrix_one_embedding]
  rw [he] at h
  have := shifted A t; have := shifted (A.submatrix e e) t
  have := Fintype.card_le_of_embedding e; omega

private theorem neig {A : Matrix ι ι K} {t : K} : t ∉ spectrum K A ↔ E A t = ⊥ := by
  rw [← spectrum_toLin', ← End.hasEigenvalue_iff_mem_spectrum, End.hasEigenvalue_iff, not_not]

private theorem disj (A : Matrix ι ι K) {u v : K} (huv : u ≠ v) : Disjoint (E A u) (E A v) :=
  (End.eigenspaces_iSupIndep A.toLin').pairwiseDisjoint huv

private theorem dim_sum (A : Matrix ι ι K) {u v : K} (huv : u ≠ v)
    (hspan : (⨆ t, E A t) = ⊤) (hs : spectrum K A ⊆ {u, v}) :
    mult A u + mult A v = Fintype.card ι := by
  have hc : E A u ⊔ E A v = ⊤ := by
    apply top_unique; rw [← hspan]; apply iSup_le; intro t
    by_cases htu : t = u; · subst t; exact le_sup_left
    by_cases htv : t = v; · subst t; exact le_sup_right
    rw [neig.mp (fun h => (hs h).elim htu htv)]; exact bot_le
  simpa [finrank_pi] using Submodule.finrank_add_eq_of_isCompl (show IsCompl (E A u) (E A v) from
    ⟨disj A huv, codisjoint_iff.mpr hc⟩)

private theorem avoid (A : Matrix ι ι K) (e : κ ↪ ι) (u v : K)
    (hd : mult A u + mult A v = Fintype.card ι)
    (hu : u ∉ spectrum K (A.submatrix e e)) (hv : v ∉ spectrum K (A.submatrix e e)) :
    Fintype.card κ ≤ min (mult A u) (mult A v) := by
  have h₁ := delete A e u; have h₂ := delete A e v
  have zero (w : K) (hw : w ∉ spectrum K (A.submatrix e e)) : mult (A.submatrix e e) w = 0 :=
    (congrArg (fun P : Submodule K (κ → K) => finrank K P) (neig.mp hw)).trans (finrank_bot K _)
  rw [zero u hu, zero_add] at h₁; rw [zero v hv, zero_add] at h₂
  have := Fintype.card_le_of_embedding e; omega

private theorem symm_spans (S : Matrix ι ι ℝ) (hs : S.IsSymm) : (⨆ t, E S t) = ⊤ := by
  let h := Matrix.isHermitian_iff_isSymm.mpr hs
  let b := h.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (ι → ℝ))
  refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i => ?_
  apply Submodule.mem_iSup_of_mem (h.eigenvalues i); apply End.mem_eigenspace_iff.mpr
  exact h.mulVec_eigenvectorBasis i

private theorem conj_mult (A : Matrix ι ι K) (U : (Matrix ι ι K)ˣ) (t : K) :
    mult ((U⁻¹).val * A * U.val) t = mult A t := by
  let I := (1 : Matrix ι ι K)
  have h : (U⁻¹).val * A * U.val - t • I = (U⁻¹).val * (A - t • I) * U.val := by
    simp [I, sub_mul, mul_sub, mul_assoc]
  have hr : ((U⁻¹).val * A * U.val - t • I).rank = (A - t • I).rank := by
    rw [h, rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp U.isUnit),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (U⁻¹).isUnit)]
  have h₁ := shifted ((U⁻¹).val * A * U.val) t; have h₂ := shifted A t
  change (_ - t • I).rank + _ = _ at h₁; rw [hr] at h₁; exact Nat.add_left_cancel (h₁.trans h₂.symm)

end Matrix.PrincipalDeletion

namespace Matrix

open Module PrincipalDeletion

/-- **Eigenspace loss under principal deletion.** Removing $t$ rows and the same columns from
a square matrix over a field lowers each geometric eigenvalue multiplicity by at most $t$.
The inequality holds simultaneously for all scalars; no diagonalizability is required.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), read in
[arXiv:2002.06082v1](https://arxiv.org/pdf/2002.06082v1#page=13), Corollary 22 and its proof,
p. 13. The source treats real symmetrizable matrices with eigenvalues at the two endpoints.
The geometric-multiplicity inequality over an arbitrary field is derived here. -/
public theorem finrank_eigenspace_le_principal_add_deleted {K ι κ : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι K) (e : κ ↪ ι) :
    ∀ t : K, finrank K (End.eigenspace A.toLin' t) ≤
      finrank K (End.eigenspace (A.submatrix e e).toLin' t) + (Fintype.card ι - Fintype.card κ) :=
  delete A e

/-- **Size of a principal submatrix avoiding two eigenvalues.** Suppose $A$ is diagonalizable
over its base field, with spectrum exactly $\{u,v\}$ and $u\ne v$. If the two eigenspaces have
dimensions $r,s$, then $r+s=n$. Any principal submatrix having neither eigenvalue has size at
most $\min(r,s)$.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), read in
[arXiv:2002.06082v1](https://arxiv.org/pdf/2002.06082v1#page=13), Corollary 22, p. 13.
They give the half-dimension bound for real symmetrizable matrices with eigenvalues at $\pm2$.
The multiplicity-sensitive arbitrary-field statement is derived here. -/
public theorem card_principal_avoiding_two_eigenvalues_le {K ι κ : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι K) (e : κ ↪ ι) {u v : K}
    (huv : u ≠ v) (hs : spectrum K A = {u, v}) (hd : (⨆ t, End.eigenspace A.toLin' t) = ⊤)
    (hu : u ∉ spectrum K (A.submatrix e e)) (hv : v ∉ spectrum K (A.submatrix e e)) :
    let r := finrank K (End.eigenspace A.toLin' u)
    let s := finrank K (End.eigenspace A.toLin' v)
    r + s = Fintype.card ι ∧ Fintype.card κ ≤ min r s := by
  have h := dim_sum A huv hd hs.le; exact ⟨h, avoid A e u v h hu hv⟩

/-- **Half-dimension bound for an induced submatrix with interior spectrum.** Let $A$ be a real
matrix similar over $\mathbb R$ to a symmetric matrix, with every eigenvalue in $\{-2,2\}$. If
every real eigenvalue of a principal submatrix belongs to $(-2,2)$, its size is at most
$\lfloor n/2\rfloor$.
In particular this applies to similarity by a positive diagonal matrix.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), read in
[arXiv:2002.06082v1](https://arxiv.org/pdf/2002.06082v1#page=13), Corollary 22, p. 13, for
real symmetrizable matrices. The version allowing arbitrary real similarity to a symmetric matrix
is proved here. -/
public theorem card_principal_of_spectrum_Ioo_neg_two_two_le_half {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (e : κ ↪ ι)
    (hsym : ∃ U : (Matrix ι ι ℝ)ˣ, ((U⁻¹).val * A * U.val).IsSymm) (hs : spectrum ℝ A ⊆ {-2, 2})
    (ht : spectrum ℝ (A.submatrix e e) ⊆ Set.Ioo (-2) 2) : Fintype.card κ ≤ Fintype.card ι / 2 := by
  obtain ⟨U, hU⟩ := hsym
  let S := (U⁻¹).val * A * U.val
  have h := dim_sum S (u := -2) (v := 2) (by norm_num) (symm_spans S hU)
    (by simpa only [S, spectrum.units_conjugate'] using hs)
  change mult ((U⁻¹).val * A * U.val) _ + mult ((U⁻¹).val * A * U.val) _ = _ at h
  rw [conj_mult, conj_mult] at h
  have h' := avoid A e (-2) 2 h
    (fun he => lt_irrefl _ (ht he).1) (fun he => lt_irrefl _ (ht he).2)
  omega

end Matrix

namespace Matrix.PrincipalDeletion

open Module LinearMap

private abbrev V (m : ℕ) := Fin m → ℝ
private abbrev Index (m a b : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin a ⊕ Fin b)

-- Two copies of each paired coordinate are swapped, with coefficient 2. Unpaired coordinates
-- carry the scalar +2 or −2 as needed by the profile.
private noncomputable def model (m a b : ℕ) : Matrix (Index m a b) (Index m a b) ℝ :=
  let H := (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
  fromBlocks (fromBlocks 0 H H 0)
    0 0 (fromBlocks ((2 : ℝ) • (1 : Matrix (Fin a) (Fin a) ℝ)) 0 0
      ((-2 : ℝ) • (1 : Matrix (Fin b) (Fin b) ℝ)))

private def vec {m a b : ℕ} (u v : V m) (w : V a) (z : V b) : Index m a b → ℝ :=
  Sum.elim (Sum.elim u v) (Sum.elim w z)

private theorem act {m a b : ℕ} (u v : V m) (w : V a) (z : V b) :
    model m a b *ᵥ vec u v w z = vec ((2 : ℝ) • v) ((2 : ℝ) • u) ((2 : ℝ) • w) ((-2 : ℝ) • z) := by
  simp [model, vec, fromBlocks_mulVec, Function.comp_def, smul_mulVec, neg_mulVec]

private theorem model_symm (m a b : ℕ) : (model m a b).IsSymm := by
  unfold model; apply IsSymm.fromBlocks
  · apply IsSymm.fromBlocks <;> simp [IsSymm]
  · simp
  · apply IsSymm.fromBlocks <;> simp [IsSymm]

private noncomputable def plus (m a b : ℕ) : (V m × V a) →ₗ[ℝ] (Index m a b → ℝ) where
  toFun x := vec x.1 x.1 x.2 0
  map_add' _ _ := by ext ((i | i) | (i | i)) <;> simp [vec]
  map_smul' _ _ := by ext ((i | i) | (i | i)) <;> simp [vec]

private noncomputable def minus (m a b : ℕ) : (V m × V b) →ₗ[ℝ] (Index m a b → ℝ) where
  toFun x := vec x.1 (-x.1) 0 x.2
  map_add' _ _ := by ext ((i | i) | (i | i)) <;> simp [vec, add_comm]
  map_smul' _ _ := by ext ((i | i) | (i | i)) <;> simp [vec]

private theorem model_dims (m a b : ℕ) :
    mult (model m a b) 2 = m + a ∧ mult (model m a b) (-2) = m + b := by
  let p := (plus m a b).codRestrict (E (model m a b) 2) fun x => by
    apply End.mem_eigenspace_iff.mpr
    change model m a b *ᵥ vec x.1 x.1 x.2 0 = (2 : ℝ) • vec x.1 x.1 x.2 0
    rw [act]; ext ((i | i) | (i | i)) <;> simp [vec, two_smul] <;> ring
  let q := (minus m a b).codRestrict (E (model m a b) (-2)) fun x => by
    apply End.mem_eigenspace_iff.mpr
    change model m a b *ᵥ vec x.1 (-x.1) 0 x.2 = (-2 : ℝ) • vec x.1 (-x.1) 0 x.2
    rw [act]; ext ((i | i) | (i | i)) <;> simp [vec, two_smul] <;> ring
  have hp : Function.Injective p := by
    intro x y he; have h := congrArg Subtype.val he
    exact Prod.ext (funext fun i => congrFun h (.inl (.inl i)))
      (funext fun j => congrFun h (.inr (.inl j)))
  have hq : Function.Injective q := by
    intro x y he; have h := congrArg Subtype.val he
    exact Prod.ext (funext fun i => congrFun h (.inl (.inl i)))
      (funext fun j => congrFun h (.inr (.inr j)))
  have h₁ := LinearMap.finrank_le_finrank_of_injective hp
  have h₂ := LinearMap.finrank_le_finrank_of_injective hq
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (E (model m a b) 2) (E (model m a b) (-2))
  rw [(disj _ (show (2 : ℝ) ≠ -2 by norm_num)).eq_bot, finrank_bot, add_zero] at eq
  have hi := (E (model m a b) 2 ⊔ E (model m a b) (-2)).finrank_le
  simp only [finrank_prod, V, finrank_fin_fun] at h₁ h₂
  simp only [Index, finrank_pi, Fintype.card_sum, Fintype.card_fin] at hi
  have bound : mult (model m a b) 2 + mult (model m a b) (-2) ≤ m + m + (a + b) :=
    eq.symm.le.trans hi
  change m + a ≤ mult (model m a b) 2 at h₁
  change m + b ≤ mult (model m a b) (-2) at h₂
  omega

private theorem reindex_mult {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι K) (e : ι ≃ κ) (t : K) :
    mult (A.reindex e e) t = mult A t := by
  have he : (A - t • (1 : Matrix ι ι K)).reindex e e = (A.reindex e e) - t • 1 := by
    simp only [reindex_apply, submatrix_sub, Pi.sub_apply, submatrix_smul, Pi.smul_apply,
      submatrix_one_equiv]
  have h := rank_reindex e e (A - t • (1 : Matrix ι ι K)); rw [he] at h
  have h₁ := shifted A t; have h₂ := shifted (A.reindex e e) t
  rw [h, ← Fintype.card_congr e] at h₂; exact Nat.add_left_cancel (h₂.trans h₁.symm)

end Matrix.PrincipalDeletion

namespace Matrix

open Module PrincipalDeletion

/-- **Sharp principal avoidance at all multiplicities.** For any $r,s\ge0$ there is a real
symmetric matrix of size $r+s$ whose $2$ and $-2$ eigenspaces span and have dimensions $r$ and
$s$, respectively. It has a zero principal submatrix of size $\min(r,s)$, so the smaller
multiplicity bound is attained. A zero multiplicity means the corresponding scalar is absent.

Source: J. McKee and C. Smyth, *Symmetrizable integer matrices having all their eigenvalues in
the interval $[-2,2]$*, Algebraic Combinatorics 3 (2020), no. 3, 775–789,
[DOI](https://doi.org/10.5802/alco.113), read in
[arXiv:2002.06082v1](https://arxiv.org/pdf/2002.06082v1#page=13), Corollary 22, p. 13.
The source gives an upper bound; the sharpness construction for each pair of multiplicities is
proved here. -/
public theorem exists_isSymm_zero_principal_min_eigenvalue_multiplicities (r s : ℕ) :
    ∃ (A : Matrix (Fin (r + s)) (Fin (r + s)) ℝ) (e : Fin (min r s) ↪ Fin (r + s)), A.IsSymm ∧
      finrank ℝ (End.eigenspace A.toLin' 2) = r ∧ finrank ℝ (End.eigenspace A.toLin' (-2)) = s ∧
      End.eigenspace A.toLin' 2 ⊔ End.eigenspace A.toLin' (-2) = ⊤ ∧ A.submatrix e e = 0 := by
  let m := min r s; let a := r - m; let b := s - m
  have h₁ : m + a = r := by dsimp [m, a]; omega
  have h₂ : m + b = s := by dsimp [m, b]; omega
  let g : Index m a b ≃ Fin (r + s) := Fintype.equivOfCardEq (by
    simp only [Index, Fintype.card_sum, Fintype.card_fin]; omega)
  let A := (model m a b).reindex g g
  let e : Fin m ↪ Fin (r + s) := ⟨fun i => g (.inl (.inl i)),
    g.injective.comp (Sum.inl_injective.comp Sum.inl_injective)⟩
  have dims := model_dims m a b
  have hr : mult A 2 = r := (reindex_mult _ g _).trans (dims.1.trans h₁)
  have hs : mult A (-2) = s := (reindex_mult _ g _).trans (dims.2.trans h₂)
  refine ⟨A, e, (model_symm ..).reindex g, hr, hs,?_,?_⟩
  · apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (E A 2) (E A (-2))
    rw [(disj A (show (2 : ℝ) ≠ -2 by norm_num)).eq_bot, finrank_bot, add_zero] at h
    exact h.trans ((congrArg₂ (· + ·) hr hs).trans (by simp))
  · ext i j; simp [A, e, model, reindex_apply, submatrix_apply]

end Matrix
