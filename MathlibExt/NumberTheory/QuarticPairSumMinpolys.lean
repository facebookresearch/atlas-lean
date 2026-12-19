/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The six pair sums for the quartic with linear coefficient eight

The quartic $X^4+8X+12$ has no cubic term, so its four roots sum to zero. Hence the two sums of
complementary pairs are negatives of each other and have the same square, and the three square
identities of the main theorem, one per partition of the roots into two pairs, cover all six
pair sums.

## References

* Keith Conrad, *Galois groups as permutation groups*, Example 4.15.
-/

open Polynomial Module
open scoped IntermediateField
namespace IntermediateField

private noncomputable def cubic {R : Type*} [CommRing R] : R[X] := X^3-48*X-64
private noncomputable def sextic {R : Type*} [CommRing R] : R[X] := X^6-48*X^2-64

private lemma irC : Irreducible (cubic : ℚ[X]) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : ℤ[X] := cubic
  have mon : f.Monic := by dsimp [f,cubic]; monicity!
  have eq : f.map (Int.castRingHom (ZMod 5))=X^3-48*X-64 := by simp [f,cubic]
  have ir : Irreducible (f.map (Int.castRingHom (ZMod 5))) := by
    rw [eq]; apply irreducible_of_degree_le_three_of_not_isRoot (by
      have nd : (X^3-48*X-64 : (ZMod 5)[X]).natDegree=3 := by compute_degree!
      rw [nd]; decide); intro x h
    exact (by decide : ∀ x : ZMod 5, x^3-48*x-64≠0) x (by simpa [IsRoot.def] using h)
  simpa [cubic,f] using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map _ f ir)

private lemma irS : Irreducible (sextic : ℚ[X]) := by
  let f : ℚ[X] := cubic; let : Fact (Irreducible f) := ⟨irC⟩
  have comp : (sextic : ℚ[X])=f.comp (X^2) := by simp [sextic,f,cubic]; ring
  rw [comp]; apply irreducible_comp irC
  let A := AdjoinRoot f; let r := AdjoinRoot.root f
  have neg : ∃ v : ℝ, v<0 ∧ v^3-48*v-64=0 := by
    let p (x : ℝ) := x^3-48*x-64
    have C : ContinuousOn p (Set.Icc (-8) (-4)) := by fun_prop
    obtain ⟨v,hv,e⟩ := intermediate_value_Icc (by norm_num : (-8:ℝ)≤ -4) C
      (show (0:ℝ)∈Set.Icc (p (-8)) (p (-4)) by norm_num [p])
    exact ⟨v,lt_of_le_of_lt hv.2 (by norm_num),e⟩
  obtain ⟨v,hv,ev⟩ := neg
  let h : f.eval₂ (algebraMap ℚ ℝ) v=0 := by simpa [f,cubic] using ev
  let φ := AdjoinRoot.lift (algebraMap ℚ ℝ) v h
  simp only [Polynomial.map_pow,map_X]
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_pow_sub_C]; decide)
  intro x hx; have eq : x^2=r := by simpa [IsRoot.def,sub_eq_zero] using hx
  have bad := congrArg φ eq; change φ (x^2)=φ (AdjoinRoot.root f) at bad
  rw [map_pow,AdjoinRoot.lift_root] at bad; linarith [sq_nonneg (φ x)]

private lemma marks {E : Type*} [Field E] [CharZero E] (s p q : E)
    (h₂ : p + q = s ^ 2) (h₁ : s * (p - q) = 8) (h₀ : p * q = 12) :
    s^6-48*s^2-64=0 := by
  calc
    s^6-48*s^2-64=s^2*((s^2)^2-48)-64 := by ring
    _ = s^2*((p+q)^2-4*(p*q))-64 := by rw [h₂,h₀]; ring
    _ = (s*(p-q))^2-64 := by ring
    _ = 0 := by rw [h₁]; norm_num

/-- **The six pair sums of a marked quartic generate sextic fields over a cubic resolvent.**
Let $E$ be a field of characteristic zero and let $a, b, c, d \in E$ be pairwise distinct with
$(X-a)(X-b)(X-c)(X-d) = X^4+8X+12$ in $E[X]$. Then the six pair sums $a+b$, $a+c$, $a+d$, $b+c$,
$b+d$, $c+d$ are pairwise distinct; for the three partitions of the roots into two pairs,
$(a+b)^2 = ab+cd$, $(a+c)^2 = ac+bd$ and $(a+d)^2 = ad+bc$; and for each of the six pair sums $s$,
the minimal polynomial of $s$ over $\mathbb{Q}$ is $X^6-48X^2-64$, the minimal polynomial of $s^2$
over $\mathbb{Q}$ is $X^3-48X-64$, and $\mathbb{Q}(s)$ has degree $2$ over $\mathbb{Q}(s^2)$.

Source: Keith Conrad, [*Galois groups as permutation groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf), Example 4.15, pp. 8–9. The pair-sum and pair-product identities indicated for checking there are derived here. -/
public theorem quartic_eight_twelve_pair_sum_minpolys {E : Type*} [Field E] [CharZero E]
    (a b c d : E) (different : [a, b, c, d].Nodup)
    (factor : (X - C a) * (X - C b) * (X - C c) * (X - C d) = (X ^ 4 + 8 * X + 12 : E[X])) :
    let sums := [a+b,a+c,a+d,b+c,b+d,c+d]
    sums.Nodup ∧ (a+b)^2=a*b+c*d ∧ (a+c)^2=a*c+b*d ∧ (a+d)^2=a*d+b*c ∧
      ∀ s ∈ sums, minpoly ℚ s=X^6-48*X^2-64 ∧ minpoly ℚ (s^2)=X^3-48*X-64 ∧
        relfinrank ℚ⟮s^2⟯ ℚ⟮s⟯=2 := by
  classical
  intro sums
  let s := a+b; let t := c+d; let p := a*b; let q := c*d
  have expanded : (X-C a)*(X-C b)*(X-C c)*(X-C d)=
      X^4-C (s+t)*X^3+C (p+q+s*t)*X^2-C (s*q+t*p)*X+C (p*q) := by
    dsimp [s,t,p,q]; simp only [map_add,map_mul]; ring
  have coeffs (i : ℕ) := congrArg (fun f : E[X] => f.coeff i) (expanded.symm.trans factor)
  have h3 := coeffs 3; have h2 := coeffs 2; have h1 := coeffs 1; have h0 := coeffs 0
  simp only [show (8:E[X])=C 8 by exact (C_ofNat 8).symm,
    show (12:E[X])=C 12 by exact (C_ofNat 12).symm,coeff_add,coeff_sub,
    coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  have total : a+b+c+d=0 := by dsimp [s,t] at h3; linear_combination -h3
  have sq1 : (a+b)^2=a*b+c*d := by dsimp [p,q,s,t] at h2; linear_combination (a+b)*total-h2
  have sq2 : (a+c)^2=a*c+b*d := by dsimp [p,q,s,t] at h2; linear_combination (a+c)*total-h2
  have sq3 : (a+d)^2=a*d+b*c := by dsimp [p,q,s,t] at h2; linear_combination (a+d)*total-h2
  have quad (u v m n : E) (ht : u+v=0) (hp : m+n=u^2) (hlin : -(u*n+v*m)=8) (hcon : m*n=12) :
      u^6-48*u^2-64=0 := marks u m n hp (by linear_combination hlin+m*ht) hcon
  have first : (a+b)^6-48*(a+b)^2-64=0 :=
    quad _ (c+d) _ _ (by linear_combination total) sq1.symm
      (by dsimp [s,t,p,q] at h1; linear_combination h1) h0
  have second : (a+c)^6-48*(a+c)^2-64=0 :=
    quad _ (b+d) _ _ (by linear_combination total) sq2.symm
      (by dsimp [s,t,p,q] at h1; linear_combination h1)
      (by dsimp [p,q] at h0; linear_combination h0)
  have third : (a+d)^6-48*(a+d)^2-64=0 :=
    quad _ (b+c) _ _ (by linear_combination total) sq3.symm
      (by dsimp [s,t,p,q] at h1; linear_combination h1)
      (by dsimp [p,q] at h0; linear_combination h0)
  have roots (x : E) (hx : x ∈ sums) : x^6-48*x^2-64=0 := by
    simp only [sums,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact first
    · exact second
    · exact third
    · rw [show b+c= -(a+d) by linear_combination total]; linear_combination third
    · rw [show b+d= -(a+c) by linear_combination total]; linear_combination second
    · rw [show c+d= -(a+b) by linear_combination total]; linear_combination first
  have no (x : E) (hx : x∈sums) : x≠0 := by
    intro e; have H := roots x hx; rw [e] at H; norm_num at H
  have distinct : sums.Nodup := by
    have n1 := no (a+b) (by simp [sums]); have n2 := no (a+c) (by simp [sums])
    have n3 := no (a+d) (by simp [sums])
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true] at different
    rcases different with ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩
    have e01 : a+b ≠ a+c := fun eq => bc (by linear_combination eq)
    have e02 : a+b ≠ a+d := fun eq => bd (by linear_combination eq)
    have e03 : a+b ≠ b+c := fun eq => ac (by linear_combination eq)
    have e04 : a+b ≠ b+d := fun eq => ad (by linear_combination eq)
    have e05 : a+b ≠ c+d := fun eq => n1 (by linear_combination (total+eq)/2)
    have e12 : a+c ≠ a+d := fun eq => cd (by linear_combination eq)
    have e13 : a+c ≠ b+c := fun eq => ab (by linear_combination eq)
    have e14 : a+c ≠ b+d := fun eq => n2 (by linear_combination (total+eq)/2)
    have e15 : a+c ≠ c+d := fun eq => ad (by linear_combination eq)
    have e23 : a+d ≠ b+c := fun eq => n3 (by linear_combination (total+eq)/2)
    have e24 : a+d ≠ b+d := fun eq => ab (by linear_combination eq)
    have e25 : a+d ≠ c+d := fun eq => ac (by linear_combination eq)
    have e34 : b+c ≠ b+d := fun eq => cd (by linear_combination eq)
    have e35 : b+c ≠ c+d := fun eq => bd (by linear_combination eq)
    have e45 : b+d ≠ c+d := fun eq => bc (by linear_combination eq)
    simp [sums,List.nodup_cons,e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45]
  refine ⟨distinct,sq1,sq2,sq3,?_⟩; intro x hx
  have R := roots x hx
  have hs : aeval x (sextic : ℚ[X])=0 := by simpa [sextic,map_ofNat] using R
  have hc : aeval (x^2) (cubic : ℚ[X])=0 := by simp [cubic,map_ofNat]; linear_combination R
  have sm : (sextic : ℚ[X]).Monic := by dsimp [sextic]; monicity!
  have cm : (cubic : ℚ[X]).Monic := by dsimp [cubic]; monicity!
  have ms := (minpoly.eq_of_irreducible_of_monic irS hs sm).symm
  have mc := (minpoly.eq_of_irreducible_of_monic irC hc cm).symm
  have ds : finrank ℚ ℚ⟮x⟯=6 := by
    rw [adjoin.finrank (show IsIntegral ℚ x from ⟨sextic,sm,hs⟩),ms]
    dsimp [sextic]; compute_degree!
  have dc : finrank ℚ ℚ⟮x^2⟯=3 := by
    rw [adjoin.finrank (show IsIntegral ℚ (x^2) from ⟨cubic,cm,hc⟩),mc]
    dsimp [cubic]; compute_degree!
  have le : ℚ⟮x^2⟯≤ℚ⟮x⟯ := adjoin_simple_le_iff.mpr
    (ℚ⟮x⟯.toSubalgebra.pow_mem (mem_adjoin_simple_self ℚ x) 2)
  let K := ℚ⟮x^2⟯; let : Algebra ℚ K := inferInstanceAs (Algebra ℚ ℚ⟮x^2⟯)
  have D := finrank_mul_finrank ℚ K (extendScalars le)
  change finrank ℚ ℚ⟮x^2⟯*finrank ℚ⟮x^2⟯ (extendScalars le)=finrank ℚ ℚ⟮x⟯ at D
  rw [ds,dc] at D; exact ⟨ms,mc,by rw [relfinrank_eq_finrank_of_le le]; omega⟩

end IntermediateField
