/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Squarefree.Basic
import MathlibExt.LinearAlgebra.Matrix.CarrollIdentity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Strongly cospectral vertices and two-vertex deletion

The two-coordinate resolvent has a common denominator with distinct linear factors.
The coefficient of a possible double pole in its determinant is a two-vector Gram determinant.
-/

public noncomputable section
namespace SimpleGraph
open Polynomial Matrix Finset
open scoped Polynomial Matrix BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev unitary {A : Matrix V V ℝ} (h : A.IsHermitian) : Matrix V V ℝ := h.eigenvectorUnitary

private def proj (U : Matrix V V ℝ) (eig : V → ℝ) (θ : ℝ) :=
  U * diagonal (fun k ↦ if eig k = θ then (1 : ℝ) else 0) * Uᵀ

/-- **Strong cospectrality of vertices.** Two vertices of a finite simple graph are strongly
cospectral if, at every adjacency eigenvalue $\theta$, their coordinate vectors have equal or
opposite projections onto the whole $\theta$-eigenspace. The sign may depend on $\theta$.
In an orthonormal eigenbasis the projector keeps all coordinates with that eigenvalue.

Source: C. Godsil and J. Smith, *Strongly cospectral vertices*, Australas. J. Combin. 88
(2024), part 1, 1–21, read in [arXiv:1709.07975v1](https://arxiv.org/pdf/1709.07975v1),
pp. 1 and 4 (definition) and Corollary 8.4, p. 16. On p. 4 they cite Fan and Godsil [6]
as a possible first explicit appearance of strongly cospectral vertices (as attributed,
not read separately). -/
@[expose] def StronglyCospectral (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  let h := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  ∀ θ : ℝ,
    let E := U * diagonal (fun k ↦ if h.eigenvalues k = θ then (1 : ℝ) else 0) * Uᵀ
    E.col u = E.col v ∨ E.col u = -E.col v

private abbrev S (eig : V → ℝ) := univ.image eig

private abbrev D (s : Finset ℝ) : ℝ[X] := ∏ a ∈ s, (X - C a)

private abbrev L (s : Finset ℝ) (a : ℝ) := D (s.erase a)

private lemma D_ne (s : Finset ℝ) : D s ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _

private lemma sameL {s : Finset ℝ} {a : ℝ} (ha : a ∈ s) : (X - C a) * L s a = D s :=
  mul_prod_erase s (fun a ↦ X - C a) ha

private lemma evalL {s : Finset ℝ} {a b : ℝ} (hb : b ∈ s) (hne : b ≠ a) : (L s a).eval b = 0 := by
  simp only [L, D, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨hne, hb⟩) (sub_self b)

private lemma evalL_ne (s : Finset ℝ) (a : ℝ) : (L s a).eval a ≠ 0 := by
  simp only [L, D, eval_prod, eval_sub, eval_X, eval_C]; apply prod_ne_zero_iff.mpr; intro b hb
  exact sub_ne_zero.mpr (ne_of_mem_erase hb).symm

private lemma copr (s : Finset ℝ) : (s:Set ℝ).Pairwise (fun a b ↦ IsCoprime (X - C a) (X - C b)) :=
  by
  intro a _ b _ ne; exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit

private lemma D_sqfree (s : Finset ℝ) : Squarefree (D s) :=
  squarefree_prod_of_pairwise_isCoprime (fun _ ha _ hb ne ↦ (copr s ha hb ne).isRelPrime)
    (fun a _ ↦ (irreducible_X_sub_C a).squarefree)

private lemma D_dvd {s : Finset ℝ} {p : ℝ[X]} : D s ∣ p ↔ ∀ a ∈ s, p.eval a = 0 := by
  constructor
  · intro dvd a ha; exact dvd_iff_isRoot.mp ((dvd_prod_of_mem _ ha).trans dvd)
  · intro h; exact prod_dvd_of_coprime (copr s) (fun a ha ↦ dvd_iff_isRoot.mpr (h a ha))

private abbrev liftP : ℝ[X] →+* RatFunc ℝ := algebraMap _ _
-- Cancellation is tested in the actual reduced denominator. No pole order is
-- assigned to a root that disappears from the quotient.

private lemma squarefree_quot {p d : ℝ[X]} (nd : d ≠ 0) (sf : Squarefree d) :
    Squarefree (liftP p / liftP (d ^ 2)).denom ↔ d ∣ p := by
  let q := liftP p / liftP (d ^ 2)
  have hi : Function.Injective liftP := IsFractionRing.injective _ _
  have d0 : liftP d ≠ 0 := (map_ne_zero_iff liftP hi).mpr nd
  constructor
  · intro good
    have same := RatFunc.num_div_denom q
    change liftP q.num / liftP q.denom = liftP p / liftP (d ^ 2) at same
    have eq : q.num * d ^ 2 = p * q.denom := by
      apply hi; simp only [map_mul]; apply (div_eq_div_iff _ _).mp same
      · exact (map_ne_zero_iff liftP hi).mpr q.denom_ne_zero
      · exact (map_ne_zero_iff liftP hi).mpr (pow_ne_zero _ nd)
    apply good.dvd_of_squarefree_of_mul_dvd_mul_right
    rw [mul_comm q.denom p, ← eq, ← sq]; apply dvd_mul_left
  · rintro ⟨h, rfl⟩; have eq : liftP (d * h) / liftP (d ^ 2) = liftP h / liftP d := by
      rw [map_mul, map_pow]; field_simp
    rw [eq]; exact sf.squarefree_of_dvd (RatFunc.denom_div_dvd _ _)

private lemma ortho {A : Matrix V V ℝ} (h : A.IsHermitian) :
    (unitary h)ᵀ * unitary h = 1 ∧ unitary h * (unitary h)ᵀ = 1 := by
  have eq : (unitary h)ᵀ = star (unitary h) := by ext; rfl
  rw [eq]; exact ⟨Unitary.coe_star_mul_self h.eigenvectorUnitary,
    Unitary.coe_mul_star_self h.eigenvectorUnitary⟩

private lemma spec {A : Matrix V V ℝ} (h : A.IsHermitian) :
    A * unitary h = unitary h * diagonal h.eigenvalues := by
  have e := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  have eq : A = unitary h * diagonal h.eigenvalues * (unitary h)ᵀ := e
  calc
    A * unitary h = (unitary h * diagonal h.eigenvalues * (unitary h)ᵀ) * unitary h :=
      congrArg (· * unitary h) eq
    _ = _ := by rw [Matrix.mul_assoc, (ortho h).1, mul_one]

private abbrev liftM (A : Matrix V V ℝ) := (C : ℝ →+* ℝ[X]).mapMatrix A
-- In the orthonormal eigenbasis the resolvent numerator has diagonal entries L_theta.
-- Multiplying by XI-A recovers the common denominator times the identity.

private def numM (U : Matrix V V ℝ) (eig : V → ℝ) : Matrix V V ℝ[X] :=
  liftM U * diagonal (fun k ↦ L (S eig) (eig k)) * liftM Uᵀ

private lemma num_eval (U : Matrix V V ℝ) (eig : V → ℝ) {θ : ℝ} (hθ : θ ∈ S eig) (i j : V) :
    ((numM U eig) i j).eval θ = (L (S eig) θ).eval θ * proj U eig θ i j := by
  unfold numM proj; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, RingHom.mapMatrix_apply,
    map_apply, eval_finsetSum, eval_mul, eval_C, mul_sum]
  apply sum_congr rfl; intro k _; by_cases eq : eig k = θ
  · rw [eq]; simp; ring
  · have z := evalL (a:=eig k) hθ (Ne.symm eq); simp [eq, z]

private lemma common {A : Matrix V V ℝ} (h : A.IsHermitian) :
    A.charmatrix * numM (unitary h) h.eigenvalues = scalar V (D (S h.eigenvalues)) := by
  let U := unitary h; let e := h.eigenvalues; let J := diagonal (fun k ↦ X - C (e k))
  have rel : A.charmatrix * liftM U = liftM U * J := by
    have eq := congrArg (fun M : Matrix V V ℝ ↦ liftM M) (spec h)
    change C.mapMatrix (A * U) = C.mapMatrix (U * diagonal e) at eq
    rw [map_mul, map_mul] at eq
    rw [charmatrix, sub_mul, eq]; apply Matrix.ext; intro i j
    simp [scalar_apply, diagonal_mul, J, mul_diagonal, liftM, RingHom.mapMatrix_apply]
    ring
  have invU : liftM U * liftM Uᵀ = 1 := by rw [← map_mul, (ortho h).2, map_one]
  have cancel : J * diagonal (fun k ↦ L (S e) (e k)) = scalar V (D (S e)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext k; exact sameL (mem_image_of_mem _ (mem_univ k))
  change A.charmatrix * (liftM U * _ * liftM Uᵀ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rel, Matrix.mul_assoc _ J, cancel, ← scalar_comm,
    Matrix.mul_assoc, invU, mul_one]
  exact fun _ ↦ Commute.all ..

private lemma adj_identity {A : Matrix V V ℝ} (h : A.IsHermitian) (i j : V) :
    A.charmatrix.adjugate i j * D (S h.eigenvalues) = A.charpoly * numM
      (unitary h) h.eigenvalues i j := by
  let N := numM (unitary h) h.eigenvalues
  have e := congrArg (fun B : Matrix V V ℝ[X] ↦ A.charmatrix.adjugate * B) (common h)
  change A.charmatrix.adjugate * (A.charmatrix * N) = A.charmatrix.adjugate * scalar V _ at e
  rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at e
  have a := congrArg (fun M : Matrix V V ℝ[X] ↦ M i j) e.symm
  simpa [scalar_apply, mul_diagonal, smul_eq_mul, charpoly] using a

private abbrev cut {R : Type*} [CommRing R] (M : Matrix V V R) (s : Finset V) :=
  (M.submatrix (Subtype.val : {x : V // x ∉ s} → V) Subtype.val).det

private lemma cut_transport {W R : Type*} [Fintype W] [DecidableEq W] [CommRing R]
    (M : Matrix V V R) (e : V ≃ W) (s : Finset V) (t : Finset W)
    (ht : ∀ i, i ∈ s ↔ e i ∈ t) : cut (M.submatrix e.symm e.symm) t = cut M s := by
  let a := e.subtypeEquiv (p:=fun i ↦ i ∉ s) (q:=fun j ↦ j ∉ t) (fun i ↦ not_congr (ht i))
  unfold cut; rw [← det_submatrix_equiv_self a (A := (M.submatrix e.symm e.symm).submatrix
    (Subtype.val : {j // j ∉ t} → W) Subtype.val)]
  congr 1; apply Matrix.ext; intro i j; change M (e.symm (e i.val)) (e.symm (e j.val)) = _; simp

-- These are the one- and two-index complementary-minor identities for adjugate entries.
-- The two cross-cofactor signs multiply to one.

private lemma finite_minors {n R} [CommRing R] (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (u v : Fin (n + 2)) (ne : u ≠ v) :
    cut M {u} = M.adjugate u u ∧ cut M {v} = M.adjugate v v ∧
    M.det * cut M {u, v} = M.adjugate u u * M.adjugate v v - M.adjugate u v * M.adjugate v u := by
  classical
  have single (i : Fin (n + 2)) : cut M {i} = (M.submatrix i.succAbove i.succAbove).det := by
    let e := (finSuccAboveEquiv i).trans (Equiv.subtypeEquivRight (fun _ ↦
      not_congr mem_singleton.symm))
    exact (det_submatrix_equiv_self e (M.submatrix (Subtype.val : {j : Fin (n + 2) // j ∉
      ({i}:Finset _)} → _) Subtype.val)).symm
  have same (i : Fin (n + 2)) : M.adjugate i i = (M.submatrix i.succAbove i.succAbove).det := by
    rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]; simp
  refine ⟨(single _).trans (same _).symm, (single _).trans (same _).symm, ?_⟩
  let e := Equiv.subtypeEquivRight (p := fun j : Fin (n + 2) ↦ j ≠ u ∧ j ≠ v)
    (q := fun j ↦ j ∉ ({u, v} : Finset _)) (fun _ ↦ by simp)
  have dd := det_submatrix_equiv_self e (M.submatrix
    (Subtype.val : {j : Fin (n + 2) // j ∉ ({u, v} : Finset _)} → _) Subtype.val)
  change (M.submatrix (Subtype.val : {j : Fin (n + 2) // j ≠ u ∧ j ≠ v} → _) Subtype.val).det =
    cut M {u, v} at dd
  rw [← dd, MetaMathlibExt.CarrollIdentity.carroll_identity n R M u v ne, same, same,
    adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix]
  have sign : (-1 : R) ^ ((v : ℕ) + (u : ℕ)) * (-1 : R) ^ ((u : ℕ) + (v : ℕ)) = 1 := by
    rw [Nat.add_comm (v : ℕ) (u : ℕ), ← sq, ← pow_mul, Nat.mul_comm, pow_mul]; simp
  linear_combination (M.submatrix v.succAbove u.succAbove).det *
    (M.submatrix u.succAbove v.succAbove).det * sign

private lemma minors {R} [CommRing R] (M : Matrix V V R) (u v : V) (ne : u ≠ v) :
    cut M {u} = M.adjugate u u ∧ cut M {v} = M.adjugate v v ∧
    M.det * cut M {u, v} = M.adjugate u u * M.adjugate v v - M.adjugate u v * M.adjugate v u := by
  classical
  have hn : 2 ≤ Fintype.card V := by have h := card_le_univ ({u, v}:Finset V); simpa [ne] using h
  let n := Fintype.card V - 2
  let e : V ≃ Fin (n + 2) := Fintype.equivFinOfCardEq (by dsimp [n]; omega)
  let B := M.submatrix e.symm e.symm
  have adj (i j) : B.adjugate (e i) (e j) = M.adjugate i j := by
    have h := adjugate_reindex e M; apply_fun (fun A ↦ A (e i) (e j)) at h
    simpa only [reindex_apply, submatrix_apply, e.symm_apply_apply] using h
  have c1 (i) : cut B {e i} = cut M {i} := cut_transport M e _ _ (fun _ ↦ by simp)
  have c2 : cut B {e u, e v} = cut M {u, v} := cut_transport M e _ _ (fun _ ↦ by simp)
  have h := finite_minors B (e u) (e v) (e.injective.ne ne)
  simpa only [c1, c2, adj, show B.det = M.det from det_submatrix_equiv_self e.symm M] using h

-- The deletion polynomial is the corresponding principal minor of the characteristic matrix.

private abbrev del (A : Matrix V V ℝ) (s : Finset V) :=
  (A.submatrix (Subtype.val : {x : V // x ∉ s} → V) Subtype.val).charpoly

private lemma cut_char (A : Matrix V V ℝ) (s : Finset V) : cut A.charmatrix s = del A s := by
  unfold cut del charpoly; congr 1; apply Matrix.ext; intro i j
  by_cases eq : i = j
  · subst j; simp [submatrix_apply]
  · simp [submatrix_apply, eq, Subtype.val_injective.ne eq]

private def pairNum (N : Matrix V V ℝ[X]) (u v : V) := N u u * N v v - N u v * N v u

private lemma quotient_eq {A : Matrix V V ℝ} (h : A.IsHermitian) (u v : V) (ne : u ≠ v) :
    liftP (del A {u, v}) / liftP A.charpoly =
      liftP (pairNum (numM (unitary h) h.eigenvalues) u v) / liftP ((D (S h.eigenvalues)) ^ 2) := by
  let d := D (S h.eigenvalues); let a := A.charmatrix.adjugate
  let N := numM (unitary h) h.eigenvalues
  have ma := (minors A.charmatrix u v ne).2.2; rw [cut_char] at ma
  change A.charpoly * del A {u, v} = a u u * a v v - a u v * a v u at ma
  have e (i j) : a i j * d = A.charpoly * N i j := adj_identity h i j
  have pol : del A {u, v} * d ^ 2 = pairNum N u v * A.charpoly := by
    apply mul_left_cancel₀ A.charpoly_monic.ne_zero
    calc A.charpoly * (del A {u, v} * d ^ 2) = (a u u * d) * (a v v * d) - (a u v * d) *
      (a v u * d) := by rw [← mul_assoc, ma]; ring
         _ = _ := by simp only [e, pairNum]; ring
  apply (div_eq_div_iff (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (D_ne _)))).2
  exact_mod_cast congrArg liftP pol

private lemma deg_num (U : Matrix V V ℝ) (eig : V → ℝ) (i j : V) :
    (numM U eig i j).natDegree < (S eig).card := by
  have ne : (S eig).Nonempty := ⟨eig i, mem_image_of_mem _ (mem_univ i)⟩
  have bound (k : V) : (L (S eig) (eig k)).natDegree ≤ (S eig).card - 1 := by
    rw [show (L (S eig) (eig k)).natDegree = ∑ a ∈ (S eig).erase (eig k), 1 by
      simpa only [natDegree_X_sub_C] using natDegree_prod_of_monic (s:=(S eig).erase (eig k))
        (f:=fun a ↦ X - C a) (fun i _ ↦ monic_X_sub_C i)]
    simp [card_erase_of_mem (mem_image_of_mem eig (mem_univ k))]
  apply lt_of_le_of_lt _ (show (S eig).card - 1 < (S eig).card by have := ne.card_pos; omega)
  unfold numM; rw [Matrix.mul_apply]; apply natDegree_sum_le_of_forall_le; intro k _
  simp only [mul_diagonal, liftM, RingHom.mapMatrix_apply, map_apply, transpose_apply]
  rw [mul_comm _ (C _)]; exact (natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans
    (bound k))

private lemma singleton_iff {A : Matrix V V ℝ} (h : A.IsHermitian) (u v : V) (ne : u ≠ v) :
    del A {u} = del A {v} ↔ ∀ θ ∈ S h.eigenvalues,
      proj (unitary h) h.eigenvalues θ u u = proj (unitary h) h.eigenvalues θ v v := by
  let s := S h.eigenvalues; let U := unitary h; let N := numM U h.eigenvalues
  have m := minors A.charmatrix u v ne; rw [cut_char, cut_char] at m
  have one (i) : A.charmatrix.adjugate i i * D s = A.charpoly * N i i := adj_identity h i i
  have eq : del A {u} = del A {v} ↔ N u u = N v v := by
    rw [m.1, m.2.1, ← mul_left_inj' (D_ne s), one, one, mul_right_inj' A.charpoly_monic.ne_zero]
  rw [eq]; constructor
  · intro hn θ hθ
    have ht := congrArg (fun p : ℝ[X] ↦ p.eval θ) hn
    change ((numM U h.eigenvalues) u u).eval θ = ((numM U h.eigenvalues) v v).eval θ at ht
    rw [num_eval U _ hθ, num_eval U _ hθ] at ht; exact mul_left_cancel₀ (evalL_ne _ _) ht
  · intro same
    apply sub_eq_zero.mp; apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (s:=s) (p:=N u u - N v v) _ _
    · intro θ hθ; dsimp only [N]; rw [eval_sub, num_eval U _ hθ, num_eval U _ hθ, same θ hθ,
        sub_self]
    · exact lt_of_le_of_lt (natDegree_sub_le ..) (max_lt (deg_num U h.eigenvalues u u)
        (deg_num U h.eigenvalues v v))

private lemma sym_proj (U : Matrix V V ℝ) (eig : V → ℝ) (θ) : (proj U eig θ).IsSymm := by
  unfold proj; unfold Matrix.IsSymm; rw [transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

private lemma idem_proj {A : Matrix V V ℝ} (h : A.IsHermitian) (θ) :
    let E := proj (unitary h) h.eigenvalues θ; E * E = E := by
  let U := unitary h; let d (k : V) : ℝ := if h.eigenvalues k = θ then 1 else 0
  let J := diagonal d
  have jj : J * J = J := by rw [diagonal_mul_diagonal]; congr 1; funext i; dsimp [d]; split_ifs <;>
    norm_num
  change (U * J * Uᵀ) * (U * J * Uᵀ) = U * J * Uᵀ
  calc _ = U * J * (Uᵀ * U) * J * Uᵀ := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [(ortho h).1, mul_one, Matrix.mul_assoc U J J, jj]

private lemma dot_proj {A : Matrix V V ℝ} (h : A.IsHermitian) (θ) (i j : V) :
    let E := proj (unitary h) h.eigenvalues θ; E.col i ⬝ᵥ E.col j = E i j := by
  let E := proj (unitary h) h.eigenvalues θ
  change (Eᵀ * E) i j = E i j; rw [(sym_proj ..).eq, idem_proj h θ]

private lemma outside {U : Matrix V V ℝ} {eig : V → ℝ} {θ} (no : θ ∉ S eig) : proj U eig θ = 0 := by
  have h (i) : eig i ≠ θ := fun eq ↦ no (eq ▸ mem_image_of_mem eig (mem_univ i))
  simp [proj, h]

-- Evaluating the cleared two-index numerator detects exactly the possible double pole.

private lemma pole_iff {A : Matrix V V ℝ} (h : A.IsHermitian) (u v : V) (ne : u ≠ v) :
    Squarefree (liftP (del A {u, v}) / liftP A.charpoly).denom ↔
    ∀ θ ∈ S h.eigenvalues, let E := proj (unitary h) h.eigenvalues θ
    E u u * E v v = E u v ^ 2 := by
  rw [quotient_eq h u v ne, squarefree_quot (D_ne _) (D_sqfree _), D_dvd]
  apply forall_congr'; intro θ; apply forall_congr'; intro hθ
  let E := proj (unitary h) h.eigenvalues θ; let c := (L (S h.eigenvalues) θ).eval θ
  have sym : E v u = E u v := (sym_proj ..).apply u v
  simp only [pairNum, eval_sub, eval_mul, num_eval _ _ hθ]
  change c * E u u * (c * E v v) - c * E u v * (c * E v u) = 0 ↔ _
  rw [sym, show c * E u u * (c * E v v) - c * E u v * (c * E u v) = c ^ 2 *
    (E u u * E v v - E u v ^ 2) by ring]
  simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), show c ≠ 0 from evalL_ne _ _,
    false_or, sub_eq_zero]; rfl

omit [DecidableEq V] in
private lemma dependent_iff (x y : V → ℝ) : ¬ LinearIndependent ℝ ![x, y] ↔
    (x ⬝ᵥ x) * (y ⬝ᵥ y) = (x ⬝ᵥ y) ^ 2 := by
  let a := x ⬝ᵥ x; let b := x ⬝ᵥ y; let c := y ⬝ᵥ y
  have xy : y ⬝ᵥ x = b := dotProduct_comm _ _
  rw [LinearIndependent.pair_iff]; constructor
  · contrapose!; intro det s t h
    have first := congrArg (fun z : V → ℝ ↦ z ⬝ᵥ x) h
    have last := congrArg (fun z : V → ℝ ↦ z ⬝ᵥ y) h
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, xy] at first last
    change s * a + t * b = 0 at first; change s * b + t * c = 0 at last
    have nz : a * c - b ^ 2 ≠ 0 := sub_ne_zero.mpr det
    constructor
    · apply (mul_eq_zero.mp (show s * (a * c - b ^ 2) =
        0 by linear_combination c * first - b * last)).resolve_right nz
    · apply (mul_eq_zero.mp (show t * (a * c - b ^ 2) =
        0 by linear_combination a * last - b * first)).resolve_right nz
  · intro det li; by_cases hx : x = 0
    · exact one_ne_zero (li 1 0 (by simp [hx])).1
    have an : a ≠ 0 := fun z ↦ hx (dotProduct_self_eq_zero.mp z)
    have z : (-b) • x + a • y = 0 := by
      apply dotProduct_self_eq_zero.mp
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, xy]
      change (-b) * ((-b) * a + a * b) + a * ((-b) * b + a * c) = 0
      linear_combination a * det
    exact an (li (-b) a z).2

omit [DecidableEq V] in
private lemma signs (x y : V → ℝ) : x = y ∨ x = -y ↔
    (x ⬝ᵥ x = y ⬝ᵥ y) ∧ ((x ⬝ᵥ x) * (y ⬝ᵥ y) = (x ⬝ᵥ y) ^ 2) := by
  constructor
  · rintro (rfl | rfl) <;> simp [sq]
  · rintro ⟨norm, prod⟩; rw [← norm, ← sq] at prod
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp prod with e | e
    · left; apply sub_eq_zero.mp; apply dotProduct_self_eq_zero.mp
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x, ← norm, ← e]; ring
    · right; apply eq_neg_iff_add_eq_zero.mpr; apply dotProduct_self_eq_zero.mp
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x, ← norm, e]; ring

/-- **Simple poles characterize parallel vertices.** Let $u,v$ be distinct vertices of a
finite simple graph. Their coordinate vectors have linearly dependent projections onto every
adjacency eigenspace if and only if the quotient of the two-vertex-deleted and original
adjacency polynomials has squarefree reduced denominator. Zero projected vectors are allowed,
and canceled factors are not poles.

Source: C. Godsil and J. Smith, *Strongly cospectral vertices*, Australas. J. Combin. 88
(2024), part 1, 1–21, read in [arXiv:1709.07975v1](https://arxiv.org/pdf/1709.07975v1),
Lemma 8.3, p. 16, with Jacobi's determinant identity in Theorem 8.1, p. 15. -/
theorem parallel_iff_squarefree_denom (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ne : u ≠ v) :
    let A := G.adjMatrix ℝ
    let φ (s : Finset V) := ((G.induce {i : V | i ∉ s}).adjMatrix ℝ).charpoly
    let h : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    let U : Matrix V V ℝ := h.eigenvectorUnitary
    (∀ θ : ℝ,
      let E := U * diagonal (fun k ↦ if h.eigenvalues k = θ then (1 : ℝ) else 0) * Uᵀ
      ¬ LinearIndependent ℝ ![E.col u, E.col v]) ↔
      Squarefree ((algebraMap ℝ[X] (RatFunc ℝ) (φ {u, v}) /
        algebraMap ℝ[X] (RatFunc ℝ) A.charpoly).denom) := by
  let A := G.adjMatrix ℝ; let h : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  let E := proj (unitary h) h.eigenvalues
  change (∀ θ, ¬ LinearIndependent ℝ ![(E θ).col u, (E θ).col v]) ↔ _
  change _ ↔ Squarefree (liftP (del A {u, v}) / liftP A.charpoly).denom
  rw [pole_iff h u v ne]; constructor
  · intro hyp θ _; simpa only [E, dot_proj h θ] using (dependent_iff _ _).mp (hyp θ)
  · intro hyp θ; apply (dependent_iff _ _).mpr
    dsimp only [E]; simp only [dot_proj h θ]; by_cases mem : θ ∈ S h.eigenvalues
    · exact hyp θ mem
    · rw [outside mem]; simp

/-- **Strong cospectrality from one- and two-vertex deletions.** Distinct vertices $u,v$ of
a finite simple graph are strongly cospectral exactly when their separate single-vertex
deletions have equal adjacency characteristic polynomials and the quotient
$\phi(G-\{u,v\})/\phi(G)$ has squarefree reduced denominator over the reals. No simplicity
of the adjacency spectrum or connectedness of the graph is required.

Source: C. Godsil and J. Smith, *Strongly cospectral vertices*, Australas. J. Combin. 88
(2024), part 1, 1–21, read in [arXiv:1709.07975v1](https://arxiv.org/pdf/1709.07975v1),
Corollary 8.4 and Lemma 8.3, p. 16; Theorem 8.1, p. 15. -/
theorem stronglyCospectral_iff_deletions (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ne : u ≠ v) :
    let φ (s : Finset V) := ((G.induce {i : V | i ∉ s}).adjMatrix ℝ).charpoly
    G.StronglyCospectral u v ↔ φ {u} = φ {v} ∧
      Squarefree ((algebraMap ℝ[X] (RatFunc ℝ) (φ {u, v}) /
        algebraMap ℝ[X] (RatFunc ℝ) (G.adjMatrix ℝ).charpoly).denom) := by
  let A := G.adjMatrix ℝ; let h : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  let E := proj (unitary h) h.eigenvalues
  change (∀ θ, (E θ).col u = (E θ).col v ∨ (E θ).col u = -(E θ).col v) ↔ _
  change _ ↔ del A {u} = del A {v} ∧ Squarefree (liftP (del A {u, v}) / liftP A.charpoly).denom
  rw [singleton_iff h u v ne, pole_iff h u v ne]
  have per (θ) := signs ((E θ).col u) ((E θ).col v)
  have one (θ) : ((E θ).col u = (E θ).col v ∨ (E θ).col u = -(E θ).col v) ↔
      (E θ u u = E θ v v ∧ E θ u u * E θ v v = E θ u v ^ 2) := by
    simpa only [E, dot_proj h θ] using per θ
  constructor
  · intro hyp; exact ⟨fun θ _ ↦ ((one θ).mp (hyp θ)).1, fun θ _ ↦ ((one θ).mp (hyp θ)).2⟩
  · rintro ⟨hd, hp⟩ θ; apply (one θ).mpr; by_cases mem : θ ∈ S h.eigenvalues
    · exact ⟨hd θ mem, hp θ mem⟩
    · simp [E, outside mem]

end SimpleGraph
