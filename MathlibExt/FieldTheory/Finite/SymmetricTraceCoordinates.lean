/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Sym.NatCard
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

/-!
# Trace coordinates for symmetric forms in odd extension degree

Pairing opposite Frobenius powers leaves only the identity power unpaired. This gives trace
coordinates for symmetric forms, with no restriction on the characteristic.
-/

namespace FiniteField.SymmetricTrace

open Module _root_.Polynomial
open LinearMap (BilinForm)

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

private noncomputable def frob (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (i : ℕ) := (frobeniusAlgEquivOfAlgebraic K L) ^ i

private theorem frob_apply (i : ℕ) (x : L) : frob K L i x = x ^ (Fintype.card K ^ i) := by
  simp only [frob, AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]

private noncomputable def term (g : L) (j : ℕ) : BilinForm K L :=
  (Algebra.traceForm K L).comp (LinearMap.mulLeft K g) (frob K L j).toLinearMap

private theorem term_eval (g : L) (j : ℕ) (x y : L) : term (K := K) g j x y =
    Algebra.trace K L (g * x * y ^ (Fintype.card K ^ j)) := by
  simp [term, Algebra.traceForm_apply, frob_apply]

private noncomputable def form {r : ℕ} (g : Fin (r + 1) → L) : BilinForm K L :=
  term (g 0) 0 + ∑ i : Fin r,
    (term (g i.succ) (i.val + 1) + (term (g i.succ) (i.val + 1)).flip)

private theorem form_eval {r : ℕ} (g : Fin (r + 1) → L) (x y : L) : form (K := K) g x y =
    Algebra.trace K L (g 0 * x * y) + ∑ i : Fin r, Algebra.trace K L (g i.succ *
      (x * y ^ (Fintype.card K ^ (i.val + 1)) + x ^ (Fintype.card K ^ (i.val + 1)) * y)) := by
  simp only [form, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.BilinForm.flip,
    LinearMap.BilinForm.flip_apply, term_eval,
    pow_zero, pow_one, mul_add, map_add]; congr 1
  apply Finset.sum_congr rfl; intro i _; congr 2 <;> ring

private theorem form_symm {r : ℕ} (g : Fin (r + 1) → L) : (form (K := K) g).IsSymm := by
  constructor; intro x y; simp only [form_eval]; congr 1
  · congr 1; ring
  · apply Finset.sum_congr rfl; intro i _; congr 2; ring

private abbrev Slots (r : ℕ) := Fin (r + 1) ⊕ Fin r

private def index {r : ℕ} : Slots r → ℕ
  | .inl i => i.val
  | .inr i => 2 * r - i.val

private theorem index_lt {r : ℕ} (j : Slots r) : index j < 2 * r + 1 := by
  cases j with
  | inl i => have := i.isLt; simp only [index]; omega
  | inr i => simp only [index]; omega

private theorem index_inj {r : ℕ} : Function.Injective (@index r) := by
  rintro (a | a) (b | b) h <;> simp only [index] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := a.isLt; have := b.isLt; omega
  · have := a.isLt; have := b.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by have := a.isLt; have := b.isLt; omega))

private noncomputable def weight {r : ℕ} (g : Fin (r + 1) → L) : Slots r → L
  | .inl j => g j
  | .inr i => frob K L (2 * r - i.val) (g i.succ)

private noncomputable def linpoly {r : ℕ} (g : Fin (r + 1) → L) : L[X] :=
  ∑ j : Slots r, monomial (Fintype.card K ^ index j) (weight (K := K) g j)

private theorem poly_coeff {r : ℕ} (g : Fin (r + 1) → L) (i : Fin (r + 1)) :
    (linpoly (K := K) g).coeff (Fintype.card K ^ i.val) = g i := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  rw [linpoly, finsetSum_coeff, Finset.sum_eq_single (Sum.inl i)]
  · simp [index, weight]
  · intro j _ hj
    have h : q ^ index j ≠ q ^ i.val := fun he => hj (index_inj ((Nat.pow_right_injective hq) he))
    simp [coeff_monomial, h, q] at *
  · simp

private theorem poly_bound {r : ℕ} (g : Fin (r + 1) → L) :
    (linpoly (K := K) g).natDegree < Fintype.card K ^ (2 * r + 1) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have h : linpoly (K := K) g ∈ degreeLT L (Fintype.card K ^ (2 * r + 1)) := by
    apply Submodule.sum_mem; intro j _
    exact monomial_coe_mem_degreeLT (⟨_, Nat.pow_lt_pow_right hq (index_lt j)⟩ : Fin _) _
  by_cases hz : linpoly (K := K) g = 0
  · simp [hz, pow_pos (by omega : 0 < Fintype.card K)]
  · exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp h)

private theorem move_frob {r : ℕ} (hd : finrank K L = 2 * r + 1) (i : Fin r) (g x y : L) :
    Algebra.trace K L (g * y * frob K L (i.val + 1) x) =
      Algebra.trace K L (x * (frob K L (2 * r - i.val) g * frob K L (2 * r - i.val) y)) := by
  classical
  let _ : Finite L := Module.finite_of_finite K
  let _ := Fintype.ofFinite L
  have hq : Fintype.card L = Fintype.card K ^ (2 * r + 1) := by
    rw [← hd]; exact Module.card_eq_pow_finrank
  have inv : frob K L (2 * r - i.val) (frob K L (i.val + 1) x) = x := by
    rw [frob_apply, frob_apply, ← pow_mul, ← pow_add,
      show (i.val + 1) + (2 * r - i.val) = 2 * r + 1 by have := i.isLt; omega, ← hq, pow_card]
  rw [← Algebra.trace_eq_of_algEquiv (frob K L (2 * r - i.val)) (g * y * _)]
  simp only [map_mul, inv]
  congr 1; ring

private theorem pack {r : ℕ} (hd : finrank K L = 2 * r + 1) (g : Fin (r + 1) → L) (x y : L) :
    form (K := K) g x y = Algebra.trace K L (x * (linpoly (K := K) g).eval y) := by
  rw [linpoly, eval_finsetSum]
  simp only [eval_monomial, Fintype.sum_sum_type, mul_add, map_add,
    Fin.sum_univ_succ (f := fun i : Fin (r + 1) => _), weight, index, Fin.val_zero, pow_zero,
    pow_one, Fin.val_succ, Finset.mul_sum, map_sum]
  simp only [form, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.BilinForm.flip,
    LinearMap.BilinForm.flip_apply, term_eval,
    pow_zero, pow_one, Finset.sum_add_distrib, add_assoc]
  congr 1
  · congr 1; ring
  · congr 1
    · apply Finset.sum_congr rfl; intro i _; congr 1; ring
    · apply Finset.sum_congr rfl; intro i _
      simpa only [frob_apply] using move_frob hd i (g i.succ) x y

private theorem injective {r : ℕ} (hd : finrank K L = 2 * r + 1) :
    Function.Injective (form (K := K) (L := L) (r := r)) := by
  classical
  let _ : Finite L := Module.finite_of_finite K
  let _ := Fintype.ofFinite L
  intro g h he
  have eval_eq (y : L) : (linpoly (K := K) g).eval y = (linpoly (K := K) h).eval y := by
    apply sub_eq_zero.mp; apply (traceForm_nondegenerate K L).2 _
    intro x; rw [Algebra.traceForm_apply, mul_sub, map_sub, ← pack hd, ← pack hd, he, sub_self]
  have hcard : Fintype.card L = Fintype.card K ^ (2 * r + 1) := by
    rw [← hd]; exact Module.card_eq_pow_finrank
  have hp : linpoly (K := K) g = linpoly (K := K) h := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ Finset.univ (fun y _ => eval_eq y)
    rw [Finset.card_univ, hcard]; exact max_lt (poly_bound g) (poly_bound h)
  funext i; rw [← poly_coeff (K := K) g i, hp, poly_coeff]

omit [Fintype K] in
private theorem form_card {r : ℕ} (hd : finrank K L = 2 * r + 1) :
    Nat.card {S : BilinForm K L // S.IsSymm} = Nat.card (Fin (r + 1) → L) := by
  classical
  let b := finBasis K L
  let I := Fin (finrank K L)
  let m := (LinearMap.BilinForm.toMatrix b).toEquiv
  let e := m.subtypeEquiv (p := fun S => S.IsSymm) (q := fun M => M.IsSymm)
    (fun S => (S.isSymm_toMatrix_iff_isSymm b).symm)
  let f : {M : Matrix I I K // M.IsSymm} ≃ {f : I → I → K // ∀ i j, f i j = f j i} := {
    toFun := fun M => ⟨fun i j => M.val i j, fun i j => M.prop.apply j i⟩
    invFun := fun f => ⟨Matrix.of f.val, Matrix.IsSymm.ext (fun i j => f.prop j i)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr ((e.trans f).trans Sym2.lift), Nat.card_fun, Nat.card_fun, Sym2.natCard,
    Nat.card_fin, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K) (V := L), ← pow_mul, hd]
  congr 1; rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
  rw [show 2 * r + 1 + 1 = (r + 1) * 2 by omega, Nat.mul_right_comm,
    Nat.mul_div_cancel _ (by decide)]
  exact Nat.mul_comm ..

end FiniteField.SymmetricTrace

namespace FiniteField

open Module SymmetricTrace

/-- **Trace coordinates for a symmetric bilinear form in odd degree.** Let $L/K$ be a finite
extension of degree $2r+1$ of a finite field of order $q$, and let $T$ denote the field trace.
A $K$-bilinear form $S$ on $L$ is symmetric if and only if there is a unique tuple
$g_0,\ldots,g_r\in L$ such that for all $x,y\in L$,

$$S(x,y)=T(g_0xy)+\sum_{i=1}^r T\bigl(g_i(xy^{q^i}+x^{q^i}y)\bigr).$$

The coefficient $g_0$ occurs only once, including in characteristic two.

Source: K.-U. Schmidt, *Quadratic and symmetric bilinear forms over finite fields and their
association schemes*, Algebraic Combinatorics 3 (2020), no. 1, 161–189,
[DOI](https://doi.org/10.5802/alco.88), read in
[arXiv:1803.04274v1](https://arxiv.org/pdf/1803.04274v1#page=24), Theorem 5.1(1), p. 24,
and proof, p. 25. This is the symmetric bilinear form representation for odd extension degree;
the quadratic form and character pairing statements are separate clauses of that theorem. -/
public theorem isSymm_iff_existsUnique_trace_coordinates (K L : Type*) [Field K] [Finite K]
    [Field L] [Algebra K L] [FiniteDimensional K L] {r : ℕ} (hd : finrank K L = 2 * r + 1)
    (S : LinearMap.BilinForm K L) :
    S.IsSymm ↔ ∃! g : Fin (r + 1) → L, ∀ x y : L,
      S x y = Algebra.trace K L (g 0 * x * y) + ∑ i : Fin r, Algebra.trace K L
        (g i.succ * (x * y ^ (Nat.card K ^ (i.val + 1)) +
          x ^ (Nat.card K ^ (i.val + 1)) * y)) := by
  classical
  let _ := Fintype.ofFinite K
  let _ : Finite L := Module.finite_of_finite K
  let e := LinearMap.BilinForm.toMatrix (finBasis K L)
  let _ : Finite (LinearMap.BilinForm K L) := Finite.of_injective e e.injective
  let f (g : Fin (r + 1) → L) : {S : LinearMap.BilinForm K L // S.IsSymm} :=
    ⟨form g, form_symm g⟩
  have inj : Function.Injective f := fun _ _ h => injective hd (congrArg Subtype.val h)
  have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, (form_card hd).symm⟩
  simp_rw [Nat.card_eq_fintype_card (α := K), ← form_eval]
  constructor
  · intro hS
    obtain ⟨g, hg⟩ := bij.surjective ⟨S, hS⟩
    have he : form (K := K) g = S := congrArg Subtype.val hg
    refine ⟨g, fun x y => by rw [he], fun h hh => injective hd ?_⟩
    ext x y; rw [he, hh]
  · rintro ⟨g, hg, _⟩
    have he : S = form g := by ext x y; exact hg x y
    rw [he]; exact form_symm g

end FiniteField
