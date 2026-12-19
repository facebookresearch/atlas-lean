/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A one-parameter family of cyclic cubic fields

## References

* Keith Conrad, *Galois groups of cubics and quartics (not in characteristic 2)*, Corollary 2.7.
-/

open Polynomial
open scoped IntermediateField
namespace IntermediateField

/-- **Irreducibility over the rationals for every integer parameter.**
For an integer $k$ and $a=k^2+k+7$, the cubic $X^3-aX+a$ is irreducible over $\mathbb Q$.

Source: Keith Conrad, [*Galois groups of cubics and quartics (not in characteristic 2)*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf), Corollary 2.7, pp. 3–4. The proof by reduction modulo 2 is written here. -/
public theorem integer_parameter_cyclic_cubic_irreducible (k : ℤ) :
    let a : ℤ := k^2+k+7
    Irreducible (X^3-C (a:ℚ)*X+C (a:ℚ) : ℚ[X]) := by
  intro a
  let F : ℤ[X] := X^3-C a*X+C a
  have hm : F.Monic := by dsimp [F]; monicity!
  have eq : F.map (Int.castRingHom ℚ)=X^3-C (a:ℚ)*X+C (a:ℚ) := by simp [F]
  have mod2 : ((a:ℤ):ZMod 2)=1 := by
    have H : ∀ t : ZMod 2, t^2+t+7=1 := by decide
    dsimp [a]; push_cast; exact H _
  have ir₂ : Irreducible (F.map (Int.castRingHom (ZMod 2))) := by
    have G : F.map (Int.castRingHom (ZMod 2))=X^3-C 1*X+C 1 := by
      simp only [F,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
        Polynomial.map_pow,map_X,map_C,Int.coe_castRingHom,mod2]
    have nd : (X^3-C 1*X+C 1 : (ZMod 2)[X]).natDegree=3 := by compute_degree!
    rw [G]; apply irreducible_of_degree_le_three_of_not_isRoot (by rw [nd]; decide)
    intro t h; change eval t _=0 at h
    exact (by decide : ∀ t : ZMod 2, t^3-t+1≠0) t (by simpa using h)
  exact eq ▸ (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (hm.irreducible_of_irreducible_map _ F ir₂)

/-- **The discriminant of the integer-parameter cubic.**
For an integer $k$ and $a=k^2+k+7$, the cubic over $\mathbb Q$ with coefficients $(1,0,-a,a)$
has polynomial $X^3-aX+a$ and discriminant $a^2(2k+1)^2$.

Source: Keith Conrad, [*Galois groups of cubics and quartics (not in characteristic 2)*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf), Corollary 2.7, pp. 3–4. The discriminant computation is written here. -/
public theorem integer_parameter_cyclic_cubic_discr (k : ℤ) :
    let a : ℤ := k^2+k+7; let Cb : Cubic ℚ := ⟨1,0,-a,a⟩
    Cb.toPoly=X^3-C (a:ℚ)*X+C (a:ℚ) ∧ Cb.discr=(a:ℚ)^2*(2*k+1)^2 := by
  intro a Cb
  refine ⟨?_,?_⟩
  · simp only [Cb,Cubic.toPoly,map_one,map_zero,map_neg,one_mul,zero_mul,add_zero]; ring
  · dsimp [Cb,Cubic.discr,a]; push_cast; ring

/-- **A cyclic cubic splitting field for every integer parameter.**
For an integer $k$ and $a=k^2+k+7$, the cubic $X^3-aX+a$ is irreducible over $\mathbb Q$ with
discriminant $a^2(2k+1)^2$. If $r$ is a root of it in a field $E$ of characteristic zero, then
$\mathbb Q(r)$ is a splitting field of the cubic over $\mathbb Q$, is Galois over $\mathbb Q$,
and its group of $\mathbb Q$-automorphisms is cyclic of order three.

Source: Keith Conrad, [*Galois groups of cubics and quartics (not in characteristic 2)*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf), Corollary 2.7, pp. 3–4. The explicit roots used for the splitting argument are derived here. -/
public theorem integer_parameter_cyclic_cubic_splitting_fields (k : ℤ) {E : Type*}
    [Field E] [CharZero E] (r : E) :
    let a : ℤ := k^2+k+7; let Cb : Cubic ℚ := ⟨1,0,-a,a⟩
    let f : ℚ[X] := X^3-C (a:ℚ)*X+C (a:ℚ); let K := ℚ⟮r⟯
    aeval r f=0 → Irreducible f ∧ Cb.discr=(a:ℚ)^2*(2*k+1)^2 ∧ f.IsSplittingField ℚ K ∧
      IsGalois ℚ K ∧ Nat.card (K ≃ₐ[ℚ] K)=3 ∧ IsCyclic (K ≃ₐ[ℚ] K) := by
  classical
  intro a Cb f K root
  let : Algebra ℚ K := inferInstanceAs (Algebra ℚ ℚ⟮r⟯)
  have ir : Irreducible f := integer_parameter_cyclic_cubic_irreducible k
  have mon : f.Monic := by dsimp [f]; monicity!
  have nd : f.natDegree=3 := by dsimp [f]; compute_degree!
  let t : K := AdjoinSimple.gen ℚ r
  have ht : aeval t f=0 := by
    have rt : r^3-(a:E)*r+a=0 := by simpa [f] using root
    have rr : t^3-(a:K)*t+a=0 := Subtype.ext rt
    simpa [f] using rr
  have rel : t^3-(a:K)*t+(a:K)=0 := by simpa [f] using ht
  let d : K := 3*t^2-a
  have sep := ir.separable
  have dn : d≠0 := by
    have H := sep.aeval_derivative_ne_zero ht
    norm_num [f,d,derivative_X_pow,map_ofNat] at H ⊢; exact H
  let s : K := (a:K)*(2*(k:K)+1)
  have ds : s^2=(4*(a:K)-27)*(a:K)^2 := by dsimp [s,a]; push_cast; ring
  have D : (s/d)^2=4*(a:K)-3*t^2 := by
    rw [div_pow]; apply (div_eq_iff (pow_ne_zero 2 dn)).mpr
    dsimp only [d]; linear_combination ds + (27*(t^3-(a:K)*t)-27*a)*rel
  let v := (-t+s/d)/2; let w := (-t-s/d)/2
  have sum : v+w= -t := by dsimp [v,w]; ring
  have prod : v*w=t^2-a := by dsimp [v,w]; linear_combination -D/4
  have factor : f.map (algebraMap ℚ K)=(X-C t)*(X-C v)*(X-C w) := by
    let : Infinite K := Infinite.of_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    apply Polynomial.funext; intro x
    simp only [f,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      map_X,map_C,
      eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_pow]
    rw [map_intCast]; linear_combination (x^2-x*t)*sum+(t-x)*prod+rel
  let : f.IsSplittingField ℚ K := ⟨
    factor ▸ ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _),by
    apply top_unique
    let b := IntermediateField.adjoin.powerBasis (show IsIntegral ℚ r from ⟨f,mon,root⟩)
    rw [←b.adjoin_gen_eq_top]; apply Algebra.adjoin_mono
    apply Set.singleton_subset_iff.mpr; apply mon.mem_rootSet.mpr
    have bg : b.gen=t := by
      exact IntermediateField.adjoin.powerBasis_gen (show IsIntegral ℚ r from ⟨f,mon,root⟩)
    rw [bg]; exact ht⟩
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field sep
  have dim : Module.finrank ℚ K=3 := by
    rw [adjoin.finrank (show IsIntegral ℚ r from ⟨f,mon,root⟩),
      ←minpoly.eq_of_irreducible_of_monic ir root mon,nd]
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have card := (IsGalois.card_aut_eq_finrank ℚ K).trans dim
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨ir,(integer_parameter_cyclic_cubic_discr k).2,inferInstance,inferInstance,card,
    isCyclic_of_prime_card card⟩

end IntermediateField
