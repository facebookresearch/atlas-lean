/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib

/-! # The cubic-modulus character and two point counts at eleven -/

namespace MetaMathlibExt
open Finset Polynomial Matrix
private abbrev F :=
  ZMod 11

private instance primeElevenCubic : Fact (Nat.Prime 11) :=
  ⟨by decide⟩

private noncomputable def g : F[X] :=
  X ^ 3 + X + C 4

private theorem gm : g.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · unfold g; compute_degree
  · norm_num [g, coeff_X_pow, coeff_X, coeff_C]

private theorem dg : g.natDegree = 3 := by unfold g; compute_degree!

private theorem gi : Irreducible g := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [dg]; decide
  · intro x; change g.eval x ≠ 0; simp only [g, eval_add, eval_pow, eval_X, eval_C]; revert x;
    decide +kernel

private def χ (x : F) : ℤ :=
  if x = 0 then 0 else if x ^ 5 = 1 then 1 else -1

private abbrev Mat :=
  Matrix (Fin 3) (Fin 3) F

private def T : Mat :=
  !![0, 0, -4; 1, 0, -1; 0, 1, 0]

private noncomputable def η (h : F[X]) :=
  χ (Algebra.norm F (AdjoinRoot.mk g h))

private theorem normT (h : F[X]) : Algebra.norm F (AdjoinRoot.mk g h) = (aeval T h).det := by
  let pb := AdjoinRoot.powerBasis gm.ne_zero
  have dim : pb.dim = 3 := (AdjoinRoot.powerBasis_dim gm.ne_zero).trans dg
  let e := finCongr dim
  let L := Algebra.leftMulMatrix pb.basis
  let f := (Matrix.reindexAlgEquiv F F e).toAlgHom.comp L
  have root : f pb.gen = T := by
    have m : pb.minpolyGen = g :=
      pb.minpolyGen_eq.trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic gm)
    ext i j; change (L pb.gen) (e.symm i) (e.symm j) = T i j
    dsimp only [L]; rw [pb.leftMulMatrix, m];
    change
      (if j.val + 1 = pb.dim then -g.coeff i.val else if i.val = j.val + 1 then 1 else 0) = _
    rw [dim]; fin_cases i <;> fin_cases j <;> norm_num [g, T, coeff_X_pow, coeff_X, coeff_C]
  have m := aeval_algHom_apply f pb.gen h
  rw [root] at m
  change (aeval T) h = (Matrix.reindex e e) (L ((aeval (AdjoinRoot.root g)) h)) at m
  rw [AdjoinRoot.aeval_eq] at m;
  rw [m, Matrix.det_reindex_self, Algebra.norm_eq_matrix_det pb.basis]

private def lowMatrix (u v w : F) : Mat :=
  !![u, -4 * w, -4 * v; v, u - w, -v - 4 * w; w, v, u - w]

private noncomputable def low (u v w : F) : F[X] :=
  C u + C v * X + C w * X ^ 2

private def D (u v w : F) : F :=
  u * (u - w) * (u - w) - u * (-v - 4 * w) * v - (-4 * w) * v * (u - w) +
        (-4 * w) * (-v - 4 * w) * w +
      (-4 * v) * v * v -
    (-4 * v) * (u - w) * w

private theorem lowNorm (u v w : F) : η (low u v w) = χ (D u v w) := by
  unfold η; rw [normT]; congr 1
  have eq : aeval T (low u v w) = lowMatrix u v w := by
    simp only [low, map_add, map_mul, map_pow, aeval_X, aeval_C]
    ext i j;
    fin_cases i <;> fin_cases j <;>
        simp [T, lowMatrix, Matrix.mul_apply, algebraMap_eq_diagonal, Fin.sum_univ_succ,
          pow_two] <;>
      ring
  rw [eq, Matrix.det_fin_three]; rfl

private abbrev Mon (n : ℕ) :=
  { p : F[X] // p.Monic ∧ p.natDegree = n }

private noncomputable def coords (n : ℕ) : Mon n ≃ (Fin n → F) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv

private theorem polyOf {n : ℕ} (v : Fin n → F) :
    ((coords n).symm v).val = X ^ n + ∑ j : Fin n, monomial j (v j) :=
  rfl

private noncomputable instance finiteCubicMonics (n : ℕ) : Fintype (Mon n) :=
  Fintype.ofEquiv (Fin n → F) (coords n).symm

private theorem small :
    (∑ h : Mon 0, η h.val) = 1 ∧ (∑ h : Mon 1, η h.val) = 3 ∧ (∑ h : Mon 2, η h.val) = 11 := by
  have c0 : ∀ v : Fin 0 → F, (((coords 0).symm v).val) = low 1 0 0 := by
    intro v
    simp [polyOf, low]
  have c1 : ∀ v : Fin 1 → F, (((coords 1).symm v).val) = low (v 0) 1 0 := by
    intro v
    rw [polyOf]; simp [low, ← C_mul_X_pow_eq_monomial]; ring
  have c2 : ∀ v : Fin 2 → F, (((coords 2).symm v).val) = low (v 0) (v 1) 1 := by
    intro v
    rw [polyOf]; simp [Fin.sum_univ_succ, low, ← C_mul_X_pow_eq_monomial]; ring
  constructor
  · rw [← (coords 0).symm.sum_comp (fun h ↦ η h.val)];
    simp only [c0, lowNorm, Fintype.sum_unique]; decide +kernel
  constructor
  · rw [← (coords 1).symm.sum_comp (fun h ↦ η h.val)]; simp only [c1, lowNorm]; decide +kernel
  · rw [← (coords 2).symm.sum_comp (fun h ↦ η h.val)]; simp only [c2, lowNorm]; decide +kernel

private noncomputable def flipPoly (p : F[X]) :=
  p - ((p %ₘ g) + (p %ₘ g))

private theorem addNeg (p : F[X]) : AdjoinRoot.mk g (flipPoly p) = -AdjoinRoot.mk g p := by
  have eq : AdjoinRoot.mk g (p %ₘ g) = AdjoinRoot.mk g p := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]
  rw [flipPoly, map_sub, map_add, eq]; ring

private theorem remFlip (p : F[X]) : (flipPoly p) %ₘ g = -(p %ₘ g) := by
  have h := congrArg (AdjoinRoot.modByMonicHom gm) (addNeg p);
  simpa only [AdjoinRoot.modByMonicHom_mk, map_neg] using h

private noncomputable def flip {n : ℕ} (hn : 3 ≤ n) (p : Mon n) : Mon n := by
  have lt3 := degree_modByMonic_lt p.val gm
  rw [degree_eq_natDegree gm.ne_zero, dg] at lt3
  have lt : ((p.val %ₘ g) + (p.val %ₘ g)).degree < p.val.degree := by
    apply lt_of_le_of_lt (degree_add_le _ _);
    rw [max_self, degree_eq_natDegree p.property.1.ne_zero, p.property.2];
    exact lt_of_lt_of_le lt3 (by exact_mod_cast hn)
  exact
    ⟨flipPoly p.val, p.property.1.sub_of_left lt,
      (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt lt)).trans p.property.2⟩

private theorem high {n : ℕ} (hn : 3 ≤ n) [Fintype (Mon n)] : (∑ h : Mon n, η h.val) = 0 := by
  have invol : Function.Involutive (flip hn) := by
    intro p; apply Subtype.ext; change flipPoly (flipPoly p.val) = p.val
    unfold flipPoly;
    rw [show ((p.val - (p.val %ₘ g + p.val %ₘ g)) %ₘ g) = -(p.val %ₘ g) from remFlip _]; ring
  have neg (p : Mon n) : η (flip hn p).val = -η p.val := by
    unfold η; change χ (Algebra.norm F (AdjoinRoot.mk g (flipPoly p.val))) = _; rw [addNeg]
    let pb := AdjoinRoot.powerBasis gm.ne_zero
    have dim : pb.dim = 3 := (AdjoinRoot.powerBasis_dim gm.ne_zero).trans dg
    simp only [Algebra.norm_eq_matrix_det pb.basis, map_neg, Matrix.det_neg, Fintype.card_fin,
      dim]
    norm_num; exact (by decide +kernel : ∀ x : F, χ (-x) = -χ x) _
  have e := Equiv.sum_comp invol.toPerm (fun p ↦ η p.val)
  change (∑ p : Mon n, η (flip hn p).val) = _ at e;
  simp only [neg, Finset.sum_neg_distrib] at e; omega

private abbrev F2 :=
  QuadraticAlgebra F (-1) 0

private instance noRootMinusOneEleven : Fact (∀ r : F, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨by decide +kernel⟩

private instance finiteQuadraticEleven : Fintype F2 :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd (-1 : F) 0).symm

private def χ2 (z : F2) :=
  χ (z.re ^ 2 + z.im ^ 2)

private theorem ident1 (a : F) : quadraticChar F a = χ a := by
  have h : ∀ a : F, a ≠ 0 → (IsSquare a ↔ a ^ 5 = 1) := by decide +kernel
  by_cases z : a = 0
  · subst a; simp [χ]
  · simp only [quadraticChar_apply, quadraticCharFun, χ, ite_eq_right z, h a z]

private theorem ident2 (a : F2) : quadraticChar F2 a = χ2 a := by
  have z0 : ∀ z : F2, z.re ^ 2 + z.im ^ 2 = 0 ↔ z = 0 := by decide +kernel
  have h : ∀ z : F2, z ≠ 0 → ((∃ y : F2, z = y * y) ↔ (z.re ^ 2 + z.im ^ 2) ^ 5 = 1) := by
    decide +kernel
  by_cases z : a = 0
  · subst a; simp [χ2, χ]
  · have e : IsSquare a ↔ (a.re ^ 2 + a.im ^ 2) ^ 5 = 1 := h a z
    simp only [quadraticChar_apply, quadraticCharFun, χ2, χ, (z0 a), ite_eq_right z, e]

private def rhs {K : Type*} [CommRing K] (x : K) :=
  x ^ 3 + x + 4

private def aff {K : Type*} [CommRing K] [Fintype K] [DecidableEq K] :=
  (univ.filter fun v : K × K ↦ v.2 ^ 2 = rhs v.1).card

private theorem data1 : (∑ x : F, χ (rhs x)) = -3 ∧ 1 + aff (K := F) = 9 := by decide +kernel

private theorem data2 : (∑ x : F2, χ2 (rhs x)) = 13 ∧ 1 + aff (K := F2) = 135 := by
  decide +kernel

/-- **The cubic character polynomial and two point counts at eleven**

Let $g=X^3+X+4$ over $\mathbb F_{11}$. It is irreducible. For $h$ monic, the character
$\eta(h)=\chi(\det(m_h))$ uses multiplication by $h$ in $\mathbb F_{11}[X]/(g)$ and
the quadratic character $\chi$, extended by zero. Its degree sums give the polynomial
$1+3T+11T^2$: every coefficient from degree three onwards vanishes. In contrast, the
elliptic curve $y^2=x^3+x+4$ has local polynomial $1-3T+11T^2$. In the base field
$\sum_x\chi(x^3+x+4)=-3$; in $\mathbb F_{121}=\mathbb F_{11}[i]$, $i^2=-1$, the
corresponding sum is $13$. Including infinity gives $9$ and $135$ points. The traces
$3,-13$ satisfy $3^2\le4\cdot11$ and $(-13)^2\le4\cdot121$.

Source: Emmanuel Kowalski, [Exponential sums over finite fields: elementary methods](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=51),
§4.1, Example 4.12, p. 49, and Corollary 3.3, p. 32. The companion matrix of the cubic
gives the character determinants. The two point counts are checked directly. -/
public theorem cubic_character_modulus_and_point_counts_at_eleven :
    letI basePrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
    let g : (ZMod 11)[X] := X ^ 3 + X + C 4
    let K := QuadraticAlgebra (ZMod 11) (-1) 0
    letI irreducibleQuadraticEleven : Fact (∀ r : ZMod 11, r ^ 2 ≠ -1 + 0 * r) :=
      ⟨by decide +kernel⟩
    letI finiteSecondField : Fintype K :=
      Fintype.ofEquiv (ZMod 11 × ZMod 11) (QuadraticAlgebra.equivProd (-1 : ZMod 11) 0).symm
    let c (h : (ZMod 11)[X]) :=
      quadraticChar (ZMod 11) (Algebra.norm (ZMod 11) (AdjoinRoot.mk g h))
    let N (E : Type) [CommRing E] [Fintype E] [DecidableEq E] :=
      1 + (univ.filter fun v : E × E ↦ v.2 ^ 2 = v.1 ^ 3 + v.1 + 4).card
    Irreducible g ∧
      (∀ x : ZMod 11, x ^ 3 + x + 4 ≠ 0) ∧
        (∀ n [Fintype { h : (ZMod 11)[X] // h.Monic ∧ h.natDegree = n }],
            (∑ h : { h : (ZMod 11)[X] // h.Monic ∧ h.natDegree = n }, c h.val) =
              if n = 0 then 1 else if n = 1 then 3 else if n = 2 then 11 else 0) ∧
          (∑ x : ZMod 11, quadraticChar (ZMod 11) (x ^ 3 + x + 4)) = -3 ∧
            (∑ x : K, quadraticChar K (x ^ 3 + x + 4)) = 13 ∧
              N (ZMod 11) = 9 ∧
                N K = 135 ∧
                  (1 - 3 * (X : ℤ[X]) + 11 * X ^ 2 =
                      1 - ((11 + 1 : ℤ) - (N (ZMod 11) : ℤ)) • X + 11 * X ^ 2) ∧
                    (3 : ℤ) ^ 2 ≤ 4 * 11 ∧
                      (-13 : ℤ) ^ 2 ≤ 4 * 121 ∧
                        Fintype.card K = 121 ∧
                          (-16 * (4 * 1 ^ 3 + 27 * 4 ^ 2) : ZMod 11) = 9 := by
  intro g' K c N
  have comp (d : F[X]) : c d = η d := ident1 _
  have v1 : (∑ x : F, quadraticChar F (rhs x)) = -3 := by simp only [ident1]; exact data1.1
  have v2 : (∑ x : F2, quadraticChar F2 (rhs x)) = 13 := by simp only [ident2]; exact data2.1
  refine
    ⟨gi, by decide +kernel, ?_, v1, v2, data1.2, data2.2, ?_, by decide, by decide, by
      decide +kernel, by decide⟩
  · intro n ft; have same : ft = finiteCubicMonics n := Subsingleton.elim _ _
    subst ft; simp_rw [comp]
    by_cases h : 3 ≤ n
    · rw [high h];
      simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, ite_false]
    · interval_cases n
      · exact small.1
      · exact small.2.1
      · exact small.2.2
  · have h : N (ZMod 11) = 9 := data1.2; rw [h]; norm_num

end MetaMathlibExt
