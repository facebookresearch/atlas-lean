/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.ReduceModChar

/-! # The polynomial Jacobi symbol of the product of the three linear primes -/

namespace MetaMathlibExt
open Polynomial UniqueFactorizationMonoid
private abbrev F := ZMod 3
private noncomputable abbrev f : F[X] := X^3-X

private lemma norm_above_linear {π : F[X]} (M : π.Monic) [Fact (Irreducible π)] (a : F) :
    Algebra.norm F (AdjoinRoot.root π-algebraMap F _ a)=(-1)^π.natDegree*π.eval a := by
  classical
  let b := AdjoinRoot.powerBasis M.ne_zero
  have C : ((Algebra.leftMulMatrix b.basis) b.gen).charpoly=π :=
    (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic M)
  rw [Algebra.norm_eq_matrix_det b.basis,map_sub,AlgHom.commutes]
  change (((Algebra.leftMulMatrix b.basis) b.gen) - Matrix.scalar _ a).det=_
  rw [← neg_sub (Matrix.scalar _ a),Matrix.det_neg,Fintype.card_fin,← Matrix.eval_charpoly,C]
  rfl

open scoped Classical in
private noncomputable def primeSign (π : F[X]) : ℤ := quadraticCharFun (AdjoinRoot π)
  (AdjoinRoot.mk π f)

private lemma factor (π : F[X]) (I : Irreducible π) (M : π.Monic) : primeSign π =
    (-1:ℤ)^π.natDegree * quadraticChar F (π.eval 0 * π.eval 1 * π.eval 2) := by
  classical
  let _ : Fact (Irreducible π) := ⟨I⟩
  have := M.finite_adjoinRoot
  let E := AdjoinRoot π
  have : Finite E := Module.finite_of_finite F
  let _ := Fintype.ofFinite E
  let v := AdjoinRoot.mk π f
  have charE : ringChar E≠2 := by rw [← Algebra.ringChar_eq F E,ZMod.ringChar_zmod_n]; decide
  have N (x : E) : quadraticChar E x = quadraticChar F (Algebra.norm F x) := by
    by_cases Z : x=0; · simp [Z]
    have NZ : Algebra.norm F x≠0 := Algebra.norm_ne_zero_iff.mpr Z
    have C₃ : ringChar F≠2 := by rw [ZMod.ringChar_zmod_n]; decide
    rw [quadraticChar_eq_pow_of_char_ne_two charE Z,quadraticChar_eq_pow_of_char_ne_two C₃ NZ]
    congr 1; apply propext
    rw [← (algebraMap F E).injective.eq_iff, map_pow,map_one,FiniteField.algebraMap_norm_eq_pow]
    simp only [Nat.card_eq_fintype_card,ZMod.card]; norm_num
    have odd := FiniteField.odd_card_of_char_ne_two charE
    rw [show (Fintype.card E-1)/2=Fintype.card E/2 by omega]
  have fac : f=(X-C (0:F))*(X-C (1:F))*(X-C (2:F)) := by
    rw [show (2:F)= -1 by decide,map_neg,map_zero,map_one]; dsimp [f]; ring
  have val : Algebra.norm F v=(-1)^π.natDegree*(π.eval 0*π.eval 1*π.eval 2) := by
    have lin (a : F) : AdjoinRoot.mk π (X-Polynomial.C a)=
        AdjoinRoot.root π-algebraMap F _ a := by rw [map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C]; rfl
    dsimp [v]; rw [fac]; simp only [map_mul,lin,norm_above_linear M]
    have J : ((-1:F)^π.natDegree)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
    linear_combination ((-1:F)^π.natDegree*(π.eval 0*π.eval 1*π.eval 2))*J
  have h := N v
  rw [val,map_mul,map_pow] at h
  have neg : quadraticChar F (-1)= -1 := by decide +kernel
  rw [neg] at h
  simp only [primeSign,v,E,quadraticChar_apply,quadraticCharFun] at h ⊢
  split_ifs at * <;> assumption

private lemma product_formula (G : Multiset F[X]) (mon : ∀ π ∈ G, π.Monic)
    (irr : ∀ π ∈ G, Irreducible π) : (G.map primeSign).prod =
      (-1:ℤ)^G.prod.natDegree * quadraticChar F (G.prod.eval 0*G.prod.eval 1*G.prod.eval 2) := by
  induction G using Multiset.induction_on with
  | empty => simp
  | cons h t ih =>
    have I := irr h (by simp); have M := mon h (by simp)
    have mt (π) (hp : π∈t) := mon π (Multiset.mem_cons_of_mem hp)
    have it (π) (hp : π∈t) := irr π (Multiset.mem_cons_of_mem hp)
    have T : t.prod.Monic := by simpa using monic_multiset_prod_of_monic t id mt
    rw [Multiset.map_cons,Multiset.prod_cons,factor h I M,ih mt it,Multiset.prod_cons,
      natDegree_mul M.ne_zero T.ne_zero,pow_add]
    simp only [eval_mul,map_mul]; ring

private lemma evMod (g : F[X]) (a : F) : (g %ₘ f).eval a=g.eval a := by
  have r : f.eval a=0 := by dsimp [f]; simp only [eval_sub,eval_pow,eval_X]; revert a; decide
  change eval₂ (RingHom.id F) a (g %ₘ f)=eval₂ (RingHom.id F) a g
  exact eval₂_modByMonic_eq_self_of_root r

private abbrev evenRows : List (F × F × F) := [(1,0,0),(1,0,1),(2,1,1),(2,2,1)]
private abbrev oddRows : List (F × F × F) := [(2,0,0),(2,0,2),(1,2,2),(1,1,2)]
private lemma table (a b c : F) (d : ℕ) :
    (-1:ℤ)^d * quadraticChar F (a*(a+b+c)*(a+b*2+c*2^2)) = 1 ↔
      (Even d ∧ (a,b,c)∈evenRows) ∨ (Odd d ∧ (a,b,c)∈oddRows) := by
  rcases Nat.even_or_odd d with e|o
  · have ne : ¬Odd d := Nat.not_odd_iff_even.mpr e
    rw [e.neg_one_pow]; simp only [e,ne,true_and,false_and,or_false,one_mul]
    revert a b c; decide +kernel
  · have ne : ¬Even d := Nat.not_even_iff_odd.mpr o
    rw [o.neg_one_pow]; simp only [o,ne,false_and,true_and,false_or]
    revert a b c; decide +kernel

open scoped Classical in
/-- **Eight residue classes determine the Jacobi symbol of the split cubic over 𝔽₃.**
Let $g$ be nonconstant, monic and coprime to $f=T^3-T$ over $\mathbf F_3$. The Jacobi symbol
$(f/g)$ multiplies the quadratic characters of $f$ in the prime residue fields of $g$,
with multiplicity. It is $(-1)^{\deg g}$ times the character of $g(0)g(1)g(2)$.
The symbol is $+1$ exactly when either $\deg g$ is even and $g\equiv1,\ T^2+1,\ T^2+T+2$ or
$T^2+2T+2\pmod f$, or $\deg g$ is odd and $g\equiv2,\ 2T^2+2,\ 2T^2+2T+1$ or $2T^2+T+1\pmod f$.
Moreover $g(0)g(1)g(2)\neq0$ and the remainder of $g$ modulo $f$ has degree less than $3$.
The hypothesis that $g$ is nonconstant follows Conrad's statement; the proof does not use it
(for $g = 1$ both sides equal $1$).

Source: K. Conrad, [*Quadratic reciprocity in odd characteristic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QRcharp.pdf),
Example 4.2, pp. 7–8, equations (4.1) and (4.2). -/
public theorem jacobi_symbol_of_t_cubed_minus_t_by_degree_and_residue_class
    (g : (ZMod 3)[X]) (mon : g.Monic) (_nonconstant : 0 < g.natDegree)
    (cop : IsCoprime g (X ^ 3 - X)) :
    let f : (ZMod 3)[X] := X^3-X
    let J := ((normalizedFactors g).map (fun π ↦ quadraticCharFun (AdjoinRoot π)
      (AdjoinRoot.mk π f))).prod
    let r := g %ₘ f; let v := (r.coeff 0,r.coeff 1,r.coeff 2)
    r.natDegree < 3 ∧ g.eval 0*g.eval 1*g.eval 2 ≠ 0 ∧
      J = (-1:ℤ)^g.natDegree * quadraticChar (ZMod 3) (g.eval 0*g.eval 1*g.eval 2) ∧
      (J = 1 ↔ (Even g.natDegree ∧ v∈[(1,0,0),(1,0,1),(2,1,1),(2,2,1)]) ∨
        (Odd g.natDegree ∧ v∈[(2,0,0),(2,0,2),(1,2,2),(1,1,2)])) := by
  classical
  let G := normalizedFactors g
  have M {π : F[X]} (h : π∈G) := (Polynomial.mem_normalizedFactors_iff mon.ne_zero).mp h
  have prod : G.prod=g := (prod_normalizedFactors_eq mon.ne_zero).trans mon.normalize_eq_self
  have value := product_formula G (fun _ h ↦ (M h).2.1) (fun _ h ↦ (M h).1)
  rw [prod] at value
  let r := g %ₘ f
  have fm : f.Monic := by dsimp [f]; monicity!
  have fd : f.natDegree=3 := natDegree_X_pow_sub_X (by decide)
  have fn : f≠1 := by intro h; rw [h,natDegree_one] at fd; contradiction
  have rd : r.natDegree<3 := (natDegree_modByMonic_lt g fm fn).trans_eq fd
  have non (a : F) : g.eval a≠0 := by
    intro Z; obtain ⟨u,v,H⟩ := cop
    have hv : f.eval a=0 := by
      dsimp [f]; simp only [eval_sub,eval_pow,eval_X]; exact (by decide : ∀ z : F, z^3-z=0) a
    have B := congrArg (eval a) H
    change eval a (u*g+v*f)=eval a 1 at B
    simp only [eval_add,eval_mul,Z,hv,mul_zero,add_zero,eval_one] at B
    exact zero_ne_one B
  refine ⟨rd,mul_ne_zero (mul_ne_zero (non 0) (non 1)) (non 2),value,?_⟩
  have ev (a : F) : g.eval a=r.coeff 0+r.coeff 1*a+r.coeff 2*a^2 := by
    rw [← evMod g a]; change r.eval₂ (RingHom.id F) a=_
    rw [eval₂_eq_sum_range' _ rd]; simp [Finset.sum_range_succ]
  change (G.map primeSign).prod=1 ↔ _
  rw [value,ev 0,ev 1,ev 2]; simp only [mul_zero,zero_pow (by decide : 2≠0),
    add_zero,one_pow,mul_one]
  exact table _ _ _ _

end MetaMathlibExt
