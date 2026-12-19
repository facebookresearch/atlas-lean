/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Affine Polynomial Relation
/-- The characteristic used for the explicit graph. -/
public instance ssGraph97Prime : Fact (Nat.Prime 97) := ⟨by decide⟩
/-- Five defines a quadratic field extension at 97. -/
public instance ssGraph97Nonsquare : Fact (¬ IsSquare (5 : ZMod 97)) := ⟨by
  rintro ⟨u,e⟩; exact (by decide +kernel : ∀ v : ZMod 97,5≠v*v) u e⟩
/-- The coordinate field with quadratic generator of square five. -/
public abbrev SSGraph97Field := QuadraticAlgebra (ZMod 97) 5 0
/-- The eight vertices, as elements of $\mathbb F_{97}(\sqrt5)$. -/
public def ssGraph97Label : Fin 8 → SSGraph97Field :=
  ![1,20,⟨76,3⟩,⟨76,-3⟩,⟨45,28⟩,⟨45,-28⟩,⟨81,22⟩,⟨81,-22⟩]
/-- The three neighbors of each vertex, with multiplicity. -/
public def ssGraph97Row : Fin 8 → Fin 3 → Fin 8 :=
  ![![1,2,3],![0,1,1],![0,3,5],![0,2,4],![3,5,7],![2,4,6],![5,7,7],![4,6,6]]
/-- A monic cubic slice of the classical modular polynomial of level two. -/
public noncomputable def ssGraph97Slice (x : SSGraph97Field) : SSGraph97Field[X] :=
  X^3 + C (-x^2+1488*x-162000)*X^2 + C (1488*x^2+40773375*x+8748000000)*X +
    C (x^3-162000*x^2+8748000000*x-157464000000000)
private abbrev v := ssGraph97Label
private abbrev r := ssGraph97Row
private lemma values (i : Fin 8) :
    let x := v i; let a := v (r i 0); let b := v (r i 1); let c := v (r i 2);
    -x^2+1488*x-162000= -(a+b+c) ∧ 1488*x^2+40773375*x+8748000000=a*b+a*c+b*c ∧
      x^3-162000*x^2+8748000000*x-157464000000000= -(a*b*c) := by
  fin_cases i <;> decide +kernel
private lemma rowPoly (i : Fin 8) : ssGraph97Slice (v i) =
    (X-C (v (r i 0)))*(X-C (v (r i 1)))*(X-C (v (r i 2))) := by
  obtain ⟨a,b,c⟩ := values i; unfold ssGraph97Slice; rw [a,b,c]
  simp only [map_mul,map_add,map_neg]; ring
private lemma rootsRow (i : Fin 8) : (ssGraph97Slice (v i)).roots =
    {v (r i 0),v (r i 1),v (r i 2)} := by
  rw [rowPoly]; simp [roots_mul,X_sub_C_ne_zero]
private lemma edge (i : Fin 8) (x : SSGraph97Field) : (ssGraph97Slice (v i)).eval x=0 ↔
    x=v (r i 0) ∨ x=v (r i 1) ∨ x=v (r i 2) := by rw [rowPoly]; simp [sub_eq_zero,or_assoc]
/-- The curve $y^2=x^3+40x+43$ over $\mathbb F_{97}$. -/
public def ssGraph97Seed : WeierstrassCurve (ZMod 97) := ⟨0,0,0,40,43⟩
public instance ssGraph97SeedElliptic : ssGraph97Seed.IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
private lemma seedCard : Nat.card ssGraph97Seed.toAffine.Point=98 := by
  rw [natCard_point_eq_natCard_affineSolutions_add_one]
  let e : {p : ZMod 97 × ZMod 97 // ssGraph97Seed.toAffine.Equation p.1 p.2} ≃
      {p : ZMod 97 × ZMod 97 // p.2^2=p.1^3+40*p.1+43} :=
    Equiv.subtypeEquivRight fun p ↦ by simp [equation_iff,ssGraph97Seed]
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; decide +kernel
private lemma seedJ : ssGraph97Seed.j=1 := by
  rw [WeierstrassCurve.j]; apply ssGraph97Seed.isUnit_Δ.mul_left_cancel
  rw [← mul_assoc,← ssGraph97Seed.coe_Δ',ssGraph97Seed.Δ'.mul_inv,one_mul,mul_one]; decide +kernel

/-- **The full two-isogeny component of the invariant one over the field of 9409 elements.**
Write $\mathbb F_{97^2}=\mathbb F_{97}(\sqrt5)$. The component of $1$ in the supersingular
$2$-isogeny graph has the eight vertices $1$, $20$, $76\pm3\sqrt5$, $45\pm28\sqrt5$,
$81\pm22\sqrt5$, the roots of $\Phi_2(j,Y)$ for each vertex $j$ giving three directed edges counted
with multiplicity. There are two self-edges at $20$ and parallel edges between $81+22\sqrt5$ and
$81-22\sqrt5$. Frobenius fixes $1$ and $20$ and swaps each conjugate pair. The curve
$y^2=x^3+40x+43$ over $\mathbb F_{97}$ has $j=1$ and $98$ points, hence trace $0$.

Source: posed as an exercise in Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring
2017, Problem Set 12, Problem 3(a), p. 5, accompanying Lecture 23, pp. 1–2,
<https://math.mit.edu/classes/18.783/2017/ProblemSet12.pdf#page=5>. The field and starting
invariant are given; the directed edges and arithmetic checks are derived. -/
public theorem supersingular_two_isogeny_component_at_97 :
    ssGraph97Seed.j=1 ∧ Nat.card ssGraph97Seed.toAffine.Point=98 ∧
    ssGraph97Seed.toAffine.frobeniusTrace=0 ∧ Function.Injective ssGraph97Label ∧
    (∀ i,(ssGraph97Slice (ssGraph97Label i)).roots =
      {ssGraph97Label (ssGraph97Row i 0),ssGraph97Label (ssGraph97Row i 1),
        ssGraph97Label (ssGraph97Row i 2)}) ∧
    (∀ x,ReflTransGen (fun a b ↦ (ssGraph97Slice a).eval b=0) 1 x ↔
      x∈Set.range ssGraph97Label) ∧
    ∀ i, ssGraph97Label i ^ 97 = ssGraph97Label (![0,1,3,2,5,4,7,6] i) := by
  have inj : ∀ i j : Fin 8,v i=v j → i=j := by decide +kernel
  refine ⟨seedJ,seedCard,?_,fun _ _ e ↦ inj _ _ e,rootsRow,?_,?_⟩
  · rw [frobeniusTrace_eq,seedCard,Nat.card_zmod]; decide
  · intro x; constructor
    · intro h; induction h with
      | refl => exact ⟨0,rfl⟩
      | tail h e ih =>
        obtain ⟨i,rfl⟩ := ih; rcases (edge i _).mp e with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩
      let reach (j : Fin 8) := ReflTransGen (fun a b ↦ (ssGraph97Slice a).eval b=0) 1 (v j)
      have st (j k : Fin 8) (ok : reach j) (t : k=r j 0 ∨ k=r j 1 ∨ k=r j 2) : reach k := by
        apply ok.tail; apply (edge j _).mpr; rcases t with rfl|rfl|rfl <;> tauto
      have h0 : reach 0 := .refl
      have h1 := st 0 1 h0 (by decide); have h2 := st 0 2 h0 (by decide)
      have h3 := st 0 3 h0 (by decide); have h4 := st 3 4 h3 (by decide)
      have h5 := st 2 5 h2 (by decide); have h6 := st 5 6 h5 (by decide)
      have h7 := st 4 7 h4 (by decide)
      fin_cases i <;> assumption
  · intro i; fin_cases i <;> decide +kernel

end MetaMathlibExt
