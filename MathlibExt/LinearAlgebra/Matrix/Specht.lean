/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import MathlibExt.RingTheory.SimpleModule.BrauerNesbittField

/-!
# Specht's trace criterion for unitary similarity

The traces of words in a complex matrix and its conjugate transpose determine its unitary
similarity class. Words need not be self-adjoint or homogeneous in the two letters.

## Main results

* `Matrix.starWord`: evaluation of two-letter words at a matrix and its adjoint.
* `Matrix.unitarilySimilar_iff_trace_starWord`: Specht's criterion with all word lengths.
-/

public section

namespace Matrix

open Module
open scoped MatrixOrder ComplexOrder InnerProductSpace MonoidAlgebra

variable {n : ℕ}

/-- **Evaluate an adjoint word.** For a complex square matrix $A$, substitute $A$ for the
letter `true` and $A^*$ for `false`, then multiply in word order. The empty word evaluates to
the identity. This encoding is derived here for the words in Gerasimova–Horn–Sergeichuk,
*Simultaneous unitary equivalences*, Linear Algebra Appl. 438 (2013), no. 10, 3829–3835,
[arXiv:1112.4446v1](https://arxiv.org/pdf/1112.4446v1#page=3), Theorem 1(b), p. 3. -/
@[expose] noncomputable def starWord (A : Matrix (Fin n) (Fin n) ℂ) :
    FreeMonoid Bool →* Matrix (Fin n) (Fin n) ℂ := FreeMonoid.lift (fun s ↦ if s then A else Aᴴ)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev G := FreeMonoid Bool
private abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin n)
private noncomputable abbrev basisH (n : ℕ) := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
private noncomputable abbrev op (n : ℕ) := Matrix.toLinAlgEquiv (basisH n)
private noncomputable def rep (A : Mat n) : Representation ℂ G (H n) :=
  (op n).toMonoidHom.comp (starWord A)

private theorem letter (A : Mat n) (s : Bool) :
    starWord A (FreeMonoid.of s) = if s then A else Aᴴ :=
  FreeMonoid.lift_eval_of _ _

-- Newton's recurrence, in characteristic zero, recovers the characteristic polynomial from
-- traces of powers. Every power of a word is itself a word.
private theorem same_charpoly {X Y : Mat n} (h : ∀ k : ℕ, (X ^ k).trace = (Y ^ k).trace) :
    X.charpoly = Y.charpoly := by
  have rev : X.charpolyRev = Y.charpolyRev := by
    apply AddMonoidAlgebra.ext; ext k : 1
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp only [← reverse_charpoly, Polynomial.coeff_zero_reverse, charpoly_monic,
          Polynomial.Monic.leadingCoeff]
      | succ m =>
        apply mul_right_cancel₀ (show (m : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
        rw [coeff_charpolyRev_succ_mul_eq_neg_sum, coeff_charpolyRev_succ_mul_eq_neg_sum]
        congr 1; apply Finset.sum_congr rfl; intro u hu
        rw [h, ih u.1 (by have := Finset.mem_antidiagonal.mp hu; omega)]
  rw [← reverse_charpoly, ← reverse_charpoly, Polynomial.reverse, Polynomial.reverse,
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at rev
  simpa only [Polynomial.reflect_reflect] using
    congrArg (Polynomial.reflect (Fintype.card (Fin n))) rev

private theorem op_adjoint (X : Mat n) : op n Xᴴ = (op n X).adjoint := by
  change toLin (basisH n) (basisH n) Xᴴ = (toLin (basisH n) (basisH n) X).adjoint
  exact X.toLin_conjTranspose (EuclideanSpace.basisFun _ _) (EuclideanSpace.basisFun _ _)

private theorem adj_letter (A : Mat n) (s : Bool) :
    ((rep A) (FreeMonoid.of s)).adjoint = rep A (FreeMonoid.of (!s)) := by
  change (op n (starWord A _)).adjoint = op n (starWord A _)
  cases s <;> simp [letter, ← op_adjoint]

-- Invariance under the two adjoint letters makes the orthogonal complement invariant too.
private theorem semisimple_rep (A : Mat n) :
    IsSemisimpleModule (MonoidAlgebra ℂ G) (rep A).asModule := by
  apply (rep A).isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp
  constructor; intro W
  let O := W.toSubmoduleᗮ
  have stable (s : Bool) {x : H n} (hx : x ∈ O) : rep A (FreeMonoid.of s) x ∈ O := by
    apply (W.toSubmodule.mem_orthogonal _).mpr; intro y hy
    rw [← LinearMap.adjoint_inner_left, adj_letter]
    exact (W.toSubmodule.mem_orthogonal _).mp hx _ (W.apply_mem_toSubmodule _ hy)
  let Z : Subrepresentation (rep A) := ⟨O, fun w ↦ by
    induction w using FreeMonoid.mulRecOn with
    | one => intro x hx; simpa using hx
    | of_mul s w ih => intro x hx; rw [map_mul]; exact stable s (ih hx)⟩
  refine ⟨Z, ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective ?_),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective ?_)⟩⟩
  · exact W.toSubmodule.orthogonal_disjoint.eq_bot
  · exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

private theorem cp_word (A : Mat n) (w : G) :
    (DistribSMul.toLinearMap ℂ (rep A).asModule (MonoidAlgebra.of ℂ G w)).charpoly =
      (starWord A w).charpoly := by
  rw [← Matrix.charpoly_toLin (starWord A w) (basisH n),
    ← LinearEquiv.charpoly_conj (rep A).asModuleEquiv.symm]
  congr 1; apply LinearMap.ext; intro x
  change MonoidAlgebra.of ℂ G w • x = _
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm]
  exact ((rep A).asModuleEquiv_symm_map_rho w ((rep A).asModuleEquiv x)).symm

private theorem intertwiner {A B : Mat n} (h : ∀ w, (starWord A w).trace = (starWord B w).trace) :
    ∃ S : Mat n, IsUnit S ∧ S * A = B * S ∧ S * Aᴴ = Bᴴ * S := by
  let := semisimple_rep A
  let := semisimple_rep B
  have span : Submodule.span ℂ (Set.range (MonoidAlgebra.of ℂ G)) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    exact Submodule.span_mono (Set.image_subset_range _ _) (MonoidAlgebra.mem_span_support_coeff x)
  obtain ⟨f⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq
    (k := ℂ) (M := (rep A).asModule) (N := (rep B).asModule) span (by
      rintro _ ⟨w,rfl⟩; rw [cp_word, cp_word]
      exact same_charpoly fun k ↦ by simpa only [map_pow] using h (w ^ k))
  let e := (rep A).asModuleEquiv.symm.trans ((f.restrictScalars ℂ).trans (rep B).asModuleEquiv)
  have comm (w : G) (v : H n) : e (rep A w v) = rep B w (e v) := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul, Representation.asModuleEquiv_map_smul,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
  let S := (op n).symm e.toLinearMap
  have he : IsUnit e.toLinearMap := (LinearMap.isUnit_iff_ker_eq_bot _).mpr
    (LinearMap.ker_eq_bot.mpr e.injective)
  have hS : IsUnit S := he.map (op n).symm
  have inter (w : G) : S * starWord A w = starWord B w * S := by
    apply (op n).injective; rw [map_mul, map_mul]; simp only [S, AlgEquiv.apply_symm_apply]
    exact LinearMap.ext (comm w)
  exact ⟨S, hS, by simpa [letter] using inter (FreeMonoid.of true),
    by simpa [letter] using inter (FreeMonoid.of false)⟩

-- The intertwiner respects both letters, so its Gram matrix commutes with A. Its positive
-- square root still commutes with A, and cancelling it leaves a unitary intertwiner.
private theorem unitary_of_intertwiner {A B S : Mat n} (hs : IsUnit S)
    (ha : S * A = B * S) (hadj : S * Aᴴ = Bᴴ * S) :
    ∃ U : unitaryGroup (Fin n) ℂ, B = U.val * A * U.valᴴ := by
  have hs' : A * Sᴴ = Sᴴ * B := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose hadj
  have hg : Commute (Sᴴ * S) A := by
    change Sᴴ * S * A = A * (Sᴴ * S)
    rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, ← hs', Matrix.mul_assoc]
  obtain ⟨U, P, hp, h, _⟩ := exists_unique_unitaryGroup_posDef_of_isUnit_det S
    ((isUnit_iff_isUnit_det _).mp hs)
  have uu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have uu' : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  have sq : P * P = Sᴴ * S := by
    rw [h, conjTranspose_mul, hp.isHermitian.eq]
    calc P * P = P * (U.valᴴ * U.val) * P := by rw [uu, mul_one]
         _ = _ := by simp only [Matrix.mul_assoc]
  have p_eq : CFC.sqrt (Sᴴ * S) = P := CFC.sqrt_unique sq hp.posSemidef.nonneg
  have hpA : Commute P A := by
    rw [← p_eq, CFC.sqrt_eq_cfc]; exact hg.cfc_nnreal NNReal.sqrt
  have cancel : U.val * A = B * U.val := by
    apply hp.isUnit.mul_right_cancel
    calc U.val * A * P = U.val * P * A := by rw [Matrix.mul_assoc, ← hpA.eq, ← Matrix.mul_assoc]
         _ = _ := by simpa only [h, Matrix.mul_assoc] using ha
  refine ⟨U, ?_⟩; rw [cancel, Matrix.mul_assoc, uu', mul_one]

/-- **Specht's criterion.** Two complex $n\times n$ matrices $A$ and $B$ are unitarily similar
if and only if $\operatorname{tr}(w(A,A^*))=\operatorname{tr}(w(B,B^*))$ for every finite word
$w$ in two noncommuting letters. Here $A^*$ denotes the conjugate transpose; the same unitary
matrix implements the similarity on the whole space.

Source: T. G. Gerasimova, R. A. Horn and V. V. Sergeichuk, *Simultaneous unitary equivalences*,
Linear Algebra Appl. 438 (2013), no. 10, 3829–3835, DOI 10.1016/j.laa.2011.09.031; read in
[arXiv:1112.4446v1](https://arxiv.org/pdf/1112.4446v1#page=3), Theorem 1(a)–(b), p. 3,
which they attribute to Specht. No finite word-length bound is asserted here. -/
theorem unitarilySimilar_iff_trace_starWord (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ U : unitaryGroup (Fin n) ℂ, B = U.val * A * U.valᴴ) ↔
      ∀ w : FreeMonoid Bool, (starWord A w).trace = (starWord B w).trace := by
  constructor
  · rintro ⟨U,hU⟩
    let φ := Unitary.conjStarAlgAut ℂ (Mat n) U
    have hφ : φ A = B := hU.symm
    have eqw (w : G) : φ (starWord A w) = starWord B w := by
      induction w using FreeMonoid.mulRecOn with
      | one => simp only [map_one]
      | of_mul s w ih =>
        have hl : φ (starWord A (FreeMonoid.of s)) = starWord B (FreeMonoid.of s) := by
          cases s
          · simp only [letter, Bool.false_eq_true, ↓reduceIte]
            exact (map_star φ A).trans (congrArg star hφ)
          · simpa only [letter, ↓reduceIte] using hφ
        rw [map_mul, map_mul, map_mul, hl, ih]
    intro w
    rw [← eqw, show φ (starWord A w) = U.val * starWord A w * U.valᴴ from rfl,
      Matrix.trace_mul_cycle, show U.valᴴ * U.val = 1 from Unitary.coe_star_mul_self U, one_mul]
  · intro h
    obtain ⟨S,hs,ha,hb⟩ := intertwiner h
    exact unitary_of_intertwiner hs ha hb

end Matrix
