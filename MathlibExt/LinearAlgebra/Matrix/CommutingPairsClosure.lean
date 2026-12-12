/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Coprime.Lemmas
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm
import MathlibExt.LinearAlgebra.Triangularization

/-!
# Approximating a commuting pair by simultaneously diagonalizable pairs

In the ordinary complex topology, the closure of pairs with a common eigenbasis consists
exactly of pairs that commute. The approximating bases need not be orthonormal or fixed.

Given a commuting pair $(A,B)$, first perturb $A$ inside the centralizer of $B$ to operators
with a cyclic vector. At each such operator $T$, the second matrix is a polynomial $p(T)$.
Approximating $T$ by a diagonalizable matrix $S$ now gives a pair $(S,p(S))$ with a common
basis, without requiring the polynomial to stay fixed throughout the first perturbation.

## Main result

* `Matrix.closure_simultaneouslyDiagonalizable_pairs`: simultaneous diagonalization in the limit.
-/

public section

namespace Matrix

open Polynomial Module Set
open scoped Polynomial

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev Op (n : ℕ) := Module.End ℂ (V n)

variable {n : ℕ}

private def orbit (T : Op n) (x : V n) : Submodule ℂ (V n) where
  carrier := {y | ∃ p : ℂ[X], (aeval T p) x = y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro y z ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨p+q, by simp⟩
  smul_mem' := by rintro c y ⟨p,rfl⟩; exact ⟨c • p, by simp⟩

private theorem orbit_stable {T : Op n} {x y : V n} (hy : y ∈ orbit T x) (p : ℂ[X]) :
    (aeval T p) y ∈ orbit T x := by
  obtain ⟨q,rfl⟩ := hy; exact ⟨p*q, by rw [map_mul]; rfl⟩

private theorem kills_of_dvd {T : Op n} {x : V n} {p q : ℂ[X]} (hd : p ∣ q)
    (hp : (aeval T p) x = 0) : (aeval T q) x = 0 := by
  obtain ⟨r,rfl⟩ := hd; rw [mul_comm, map_mul, mul_apply_eq_comp, hp, map_zero]

-- A sum of cyclic generators for coprime primary blocks generates each of the summands.
private theorem isolate {k : ℕ} (T : Op n) (w : Fin k → V n) (f : Fin k → ℂ[X])
    (hf : ∀ i, (aeval T (f i)) (w i) = 0) (hc : Pairwise fun i j ↦ IsCoprime (f i) (f j))
    (i : Fin k) : w i ∈ orbit T (∑ j, w j) := by
  classical
  let g := ∏ j ∈ Finset.univ.erase i, f j
  have hcop : IsCoprime (f i) g :=
    IsCoprime.prod_right fun j hj ↦ hc (Finset.ne_of_mem_erase hj).symm
  obtain ⟨u,v,e⟩ := hcop
  have one_i : (aeval T (v*g)) (w i) = w i := by
    have he := congrArg (fun p : ℂ[X] ↦ (aeval T p) (w i)) e
    simpa only [map_add, map_one, LinearMap.add_apply, map_mul, mul_apply_eq_comp, hf, map_zero,
      zero_add, one_apply_eq_self] using he
  refine ⟨v*g, ?_⟩; rw [map_sum, Finset.sum_eq_single i]
  · exact one_i
  · intro j _ hj
    have hd : f j ∣ g := Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    exact kills_of_dvd (hd.trans (dvd_mul_left g v)) (hf j)
  · simp

-- In a Jordan-chain basis for B, shift the diagonal of each block to a distinct scalar without
-- changing its nilpotent part. The new operator still commutes with B and has a cyclic vector.
private theorem cyclic_direction (B : Op n) :
    ∃ T : Op n, Commute B T ∧ ∃ x : V n, orbit T x = ⊤ := by
  classical
  obtain ⟨k,d,μ,b,hzero,hsucc,_⟩ := Module.End.exists_jordanBasis_of_charpoly_splits B
    (IsAlgClosed.splits _)
  let tag (i : Fin k) : ℂ := (i.val : ℂ)
  let L : Op n := b.constr ℂ fun z ↦ (tag z.1 - μ z.1) • b z
  have hL (i : Fin k) (j : Fin (d i + 1)) : L (b ⟨i,j⟩) = (tag i - μ i) • b ⟨i,j⟩ :=
    b.constr_basis _ _ _
  let T := B + L
  have hBL : Commute B L := by
    apply b.ext; rintro ⟨i,j⟩; change B (L (b ⟨i,j⟩)) = L (B (b ⟨i,j⟩))
    refine Fin.cases ?_ (fun s ↦ ?_) j
    · rw [hL, map_smul, hzero, map_smul, hL, smul_comm]
    · rw [hL, map_smul, hsucc, map_add, map_smul, hL, hL, smul_add, smul_comm]
  let f (i : Fin k) : ℂ[X] := X - C (tag i)
  let N (i : Fin k) := aeval T (f i)
  have act (i : Fin k) (j : Fin (d i + 1)) : N i (b ⟨i,j⟩) = B (b ⟨i,j⟩) - μ i • b ⟨i,j⟩ := by
    simp only [N, f, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
    change B _ + L _ - _ = _; rw [hL, sub_smul]; abel
  have nz (i) : N i (b ⟨i,0⟩) = 0 := by rw [act, hzero, sub_self]
  have ns (i) (j : Fin (d i)) : N i (b ⟨i,j.succ⟩) = b ⟨i,j.castSucc⟩ := by
    rw [act, hsucc, add_sub_cancel_left]
  let w (i : Fin k) := b ⟨i,Fin.last (d i)⟩
  let F (i : Fin k) := f i ^ (d i + 1)
  have kill (i) (j : Fin (d i + 1)) : (N i ^ (j.val+1)) (b ⟨i,j⟩) = 0 := by
    induction j using Fin.induction with
    | zero => simpa using nz i
    | succ j ih => rw [Fin.val_succ, pow_succ, mul_apply_eq_comp, ns]; exact ih
  have hc : Pairwise fun i j ↦ IsCoprime (F i) (F j) := by
    intro i j hij
    apply IsCoprime.pow
    apply isCoprime_X_sub_C_of_isUnit_sub
    refine (sub_ne_zero.mpr ?_).isUnit
    intro he; apply hij; apply Fin.ext
    change (i.val : ℂ) = j.val at he
    exact_mod_cast he
  let v := ∑ i, w i
  have gen (i) : w i ∈ orbit T v := isolate T w F (fun i ↦ by
    simpa only [F, map_pow, N, w, Fin.val_last] using kill i (Fin.last (d i))) hc i
  refine ⟨T, (Commute.refl B).add_right hBL, v, ?_⟩
  apply top_unique; rw [← b.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  induction j using Fin.reverseInduction with
  | last => exact gen i
  | cast j ih => exact ns i j ▸ orbit_stable ih (f i)

private def conjBy (P : (M n)ˣ) : M n →ₐ[ℂ] M n where
  toFun X := P.val * X * (↑P⁻¹ : M n)
  map_zero' := by simp
  map_add' X Y := by simp only [mul_add, add_mul]
  map_one' := by simp
  map_mul' X Y := by simp [Matrix.mul_assoc]
  commutes' r := by rw [← Algebra.commutes r P.val]; simp [Matrix.mul_assoc]

private def Diag (n : ℕ) : Set (M n) := {A | ∃ (P : (M n)ˣ) (d : V n),
  A = conjBy P (diagonal d)}
private def PairDiag (n : ℕ) : Set (M n × M n) := {p | ∃ (P : (M n)ˣ) (d e : V n),
  p.1 = conjBy P (diagonal d) ∧ p.2 = conjBy P (diagonal e)}

private theorem upper_distinct {T : M n} (ht : T.IsUpperTriangular)
    (hi : Function.Injective T.diag) : T ∈ Diag n := by
  classical
  let f : Op n := T.toLin'
  have he (i) : f.HasEigenvalue (T.diag i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      T.charpoly_of_isUpperTriangular ht, Polynomial.isRoot_prod]
    exact ⟨i, Finset.mem_univ _, by simp [Matrix.diag]⟩
  choose v hv using fun i ↦ (he i).exists_hasEigenvector
  have li := f.eigenvectors_linearIndependent' T.diag hi v hv
  let b := basisOfLinearIndependentOfCardEqFinrank' v li (by simp)
  have bi (i) : b i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i
  have eq : LinearMap.toMatrix b b f = diagonal T.diag := by
    apply Matrix.ext; intro i j
    rw [LinearMap.toMatrix_apply, show f (b j) = T.diag j • b j by
      simpa only [bi] using Module.End.mem_eigenspace_iff.mp (hv j).1]
    by_cases e : i = j
    · subst j; simp
    · simp [e]
  let std := Pi.basisFun ℂ (Fin n)
  let P : (M n)ˣ := ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b,
    b.toMatrix_mul_toMatrix_flip std⟩
  refine ⟨P,T.diag,?_⟩
  change T = std.toMatrix b * diagonal T.diag * b.toMatrix std
  rw [← eq, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  simp [std, f, LinearMap.toMatrix_eq_toMatrix']

private theorem diag_perturb {T : M n} (ht : T.IsUpperTriangular) : T ∈ closure (Diag n) := by
  classical
  let d (i : Fin n) : ℂ := i.val
  let g (z : ℂ) := T + z • diagonal d
  let bad := Set.range fun p : Fin n × Fin n ↦ (T.diag p.2 - T.diag p.1) / (d p.1 - d p.2)
  have maps : Set.MapsTo g badᶜ (Diag n) := by
    intro z hz; apply upper_distinct
    · intro i j hji; change T i j + z * diagonal d i j = 0
      have hn : i ≠ j := ne_of_gt hji
      simp [ht hji, hn]
    · intro i j hij; by_contra hne
      have hd : d i ≠ d j := by
        intro e; apply hne; apply Fin.ext; exact_mod_cast (show (i.val : ℂ) = j.val from e)
      apply hz; refine ⟨(i,j), ?_⟩
      change (T.diag j - T.diag i) / (d i - d j) = z
      apply (div_eq_iff (sub_ne_zero.mpr hd)).mpr
      change T i i + z * diagonal d i i = T j j + z * diagonal d j j at hij
      simp only [diagonal_apply_eq] at hij
      change T j j - T i i = _; linear_combination -hij
  have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hz : (0 : ℂ) ∈ closure badᶜ := (Set.finite_range _).countable.dense_compl ℂ 0
  simpa [g] using maps.closure hc hz

private theorem dense_diag : Dense (Diag n) := by
  intro A
  obtain ⟨P,T,hP,ht,ha⟩ :=
    MathlibExt.LinearAlgebra.TriangularizationWanted.exists_upperTriangular_similar_of_splits A
      (IsAlgClosed.splits _)
  obtain ⟨U,rfl⟩ := hP
  have maps : Set.MapsTo (conjBy U) (Diag n) (Diag n) := by
    rintro Y ⟨Q,d,rfl⟩; exact ⟨U*Q,d,by simp [conjBy, Matrix.mul_assoc]⟩
  have hc : Continuous (conjBy U) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have he : A = conjBy U T := by simpa [conjBy, Matrix.nonsing_inv_apply] using ha
  exact he ▸ maps.closure hc (diag_perturb ht)

private theorem polynomial_pair (A : M n) (p : ℂ[X]) : (A, aeval A p) ∈ closure (PairDiag n) := by
  have maps : Set.MapsTo (fun X : M n ↦ (X, aeval X p)) (Diag n) (PairDiag n) := by
    rintro X ⟨P,d,rfl⟩
    refine ⟨P,d,aeval d p,rfl,?_⟩
    change aeval (conjBy P (diagonal d)) p = conjBy P (diagonal (aeval d p))
    rw [aeval_algHom_apply (conjBy P)]
    exact congrArg (conjBy P) (aeval_algHom_apply (diagonalAlgHom ℂ : (Fin n → ℂ) →ₐ[ℂ] M n) d p)
  exact maps.closure (continuous_id.prodMk p.continuous_aeval) (dense_diag A)

private theorem commute_poly {R : Type*} [Ring R] [Algebra ℂ R] {S T : R}
    (h : Commute S T) (p : ℂ[X]) : Commute S (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial k c =>
    rw [aeval_monomial]
    exact (show Commute S (algebraMap ℂ R c) from (Algebra.commutes c S).symm).mul_right
      (h.pow_right k)

private theorem polynomial_of_cyclic {A B : M n} (hab : Commute A B) (x : V n)
    (hx : orbit (toLinAlgEquiv' A) x = ⊤) : ∃ p : ℂ[X], B = aeval A p := by
  let φ : M n ≃ₐ[ℂ] Op n := toLinAlgEquiv'
  have surj (y : V n) : ∃ q : ℂ[X], aeval (φ A) q x = y := by
    have h : y ∈ orbit (φ A) x := hx ▸ Submodule.mem_top
    exact h
  obtain ⟨p,hp⟩ := surj (φ B x)
  refine ⟨p, φ.injective ?_⟩
  rw [← aeval_algHom_apply]; apply LinearMap.ext; intro y
  obtain ⟨q,rfl⟩ := surj y
  have h1 := commute_poly (hab.symm.map φ) q
  have h2 := (Commute.all q p).map (aeval (φ A))
  calc φ B ((aeval (φ A) q) x) = (aeval (φ A) q) (φ B x) := LinearMap.congr_fun h1.eq x
       _ = (aeval (φ A) p) ((aeval (φ A) q) x) := by rw [← hp]; exact LinearMap.congr_fun h2.eq x

-- Evaluate a polynomial matrix pencil entrywise. Its polynomial orbit columns form the
-- identity at t = 1, so their determinant can vanish at only finitely many t.
private theorem commuting_mem {A B : M n} (hab : Commute A B) : (A,B) ∈ closure (PairDiag n) := by
  classical
  let φ : M n ≃ₐ[ℂ] Op n := toLinAlgEquiv'
  obtain ⟨S,hS,x,hx⟩ := cyclic_direction (φ B)
  let D := φ.symm S
  have hD : Commute B D := by simpa only [D, AlgEquiv.symm_apply_apply] using hS.map φ.symm
  let g (z : ℂ) := (1-z) • A + z • D
  have gc (z : ℂ) : Commute (g z) B := (hab.smul_left _).add_left (hD.symm.smul_left _)
  have coeffs (j : Fin n) : ∃ p : ℂ[X], aeval S p x = Pi.single j 1 := by
    have h : Pi.single j 1 ∈ orbit S x := hx ▸ Submodule.mem_top
    exact h
  choose p hp using coeffs
  let G : Matrix (Fin n) (Fin n) ℂ[X] := of fun i j ↦ (1-X) * C (A i j) + X * C (D i j)
  let K : Matrix (Fin n) (Fin n) ℂ[X] := of fun i j ↦ ((aeval G (p j)) *ᵥ (C ∘ x)) i
  let ev (z : ℂ) := (aeval z : ℂ[X] →ₐ[ℂ] ℂ).mapMatrix (m := Fin n)
  have evalG (z : ℂ) : ev z G = g z := by
    apply Matrix.ext; intro i j
    change aeval z ((1-X) * C (A i j) + X * C (D i j)) = (1-z) * A i j + z * D i j
    simp only [coe_aeval_eq_eval, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]
  have col (z : ℂ) (i j : Fin n) : ev z K i j = (aeval (φ (g z)) (p j)) x i := by
    change (aeval z : ℂ[X] →ₐ[ℂ] ℂ).toRingHom (((aeval G (p j)) *ᵥ (C ∘ x)) i) = _
    rw [RingHom.map_mulVec (aeval z).toRingHom]
    have ex : (aeval z).toRingHom ∘ (C ∘ x) = x := by funext l; simp
    rw [ex]; change (ev z (aeval G (p j)) *ᵥ x) i = _
    rw [← aeval_algHom_apply, evalG, aeval_algHom_apply φ]; rfl
  have one : ev 1 K = 1 := by
    apply Matrix.ext; intro i j
    rw [col, show g 1 = D by simp [g], show φ D = S from φ.apply_symm_apply _, hp]
    simp [Pi.single_apply, Matrix.one_apply]
  have det_eval (z : ℂ) : K.det.eval z = (ev z K).det := (Polynomial.evalRingHom z).map_det K
  have hn : K.det ≠ 0 := by
    intro hh; have he := det_eval 1; rw [hh, one] at he; simp at he
  let good := {z : ℂ | ¬ K.det.IsRoot z}
  have dense : Dense good := (Polynomial.finite_setOfPred_isRoot hn).countable.dense_compl ℂ
  have gm : Set.MapsTo (fun z ↦ (g z,B)) good (closure (PairDiag n)) := by
    intro z hz
    have unit : IsUnit (ev z K) := (isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr <| by
      rw [← det_eval]; exact hz
    have top : orbit (φ (g z)) x = ⊤ := by
      apply Submodule.eq_top_iff'.mpr; intro y
      obtain ⟨v,rfl⟩ := mulVec_surjective_iff_isUnit.mpr unit y
      have repr : (ev z K) *ᵥ v = ∑ j, v j • ((aeval (φ (g z)) (p j)) x) := by
        funext i; simp [mulVec, dotProduct, col, Finset.sum_apply, mul_comm]
      rw [repr]; apply Submodule.sum_mem; intro j _
      exact Submodule.smul_mem _ _ (show (aeval (φ (g z)) (p j)) x ∈ orbit (φ (g z)) x from ⟨_,rfl⟩)
    obtain ⟨q,hq⟩ := polynomial_of_cyclic (gc z) x top
    exact hq ▸ polynomial_pair (g z) q
  have cont : Continuous g := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  simpa only [g, sub_zero, one_smul, zero_smul, add_zero, closure_closure] using
    gm.closure (cont.prodMk continuous_const) (dense 0)

/-- **Approximate simultaneous diagonalization of commuting pairs.** In the ordinary product
of the complex matrix topologies, the closure of the pairs of $n\times n$ matrices diagonal in
one common basis is precisely the set of commuting pairs. Both matrices may move, and the
basis used in each approximating pair may vary.

Source: R. N. Gumerov and S. I. Vidunov, *Approximation by matrices with simple spectra*,
Lobachevskii J. Math. 37 (2016), no. 3, 240–243, DOI 10.1134/S1995080216030112. The copy read is
*On matrices with simple spectra arising from tensor products*,
[arXiv:1504.08034v1](https://arxiv.org/pdf/1504.08034v1#page=1), Introduction, p. 1. There they
state approximate simultaneous diagonalizability for complex commuting pairs, attributing it to
Motzkin and Taussky, Theorem 5. The proof using cyclic vectors and a polynomial pencil is derived
here. -/
theorem closure_simultaneouslyDiagonalizable_pairs (n : ℕ) :
    closure {p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ |
      ∃ (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d e : Fin n → ℂ),
        p.1 = P.val * diagonal d * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) ∧
        p.2 = P.val * diagonal e * (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ)} =
      {p | Commute p.1 p.2} := by
  change closure (PairDiag n) = _
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_eq (continuous_fst.mul continuous_snd)
      (continuous_snd.mul continuous_fst))
    rintro p ⟨P,d,e,hd,he⟩
    change Commute p.1 p.2
    rw [hd, he]
    exact (show Commute (diagonal d) (diagonal e) by
      simp only [Commute, SemiconjBy, diagonal_mul_diagonal, mul_comm]).map (conjBy P)
  · rintro ⟨A,B⟩ h; exact commuting_mem h

end Matrix
