/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TwoFields
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev Poly := ℚ[X]
/-- The two minimal equations, in conductor order. -/
public def W (R : Type*) [CommRing R] (large : Bool) : WeierstrassCurve R :=
  if large then ⟨0,0,1,-7,6⟩ else ⟨0,0,1,-1,0⟩
/-- The cubic for z=2x on nonzero two-torsion. -/
public def f (R : Type*) [CommRing R] : Bool → R[X]
  | false => 2 + (-4)*X + X^3
  | true => 50 + (-28)*X + X^3
private def evalF {R : Type*} [CommRing R] (b : Bool) (z : R) := if b then z^3-28*z+50 else
    z^3-4*z+2
private lemma roots {R : Type*} [Field R] [CharZero R] [DecidableEq R] (b : Bool) (x y : R)
    (h : (W R b).toAffine.Nonsingular x y) :
    2 • (Point.some x y h)=0 ↔ y= -1/2 ∧ (f R b).eval (2*x)=0 := by
  let E := (W R b).toAffine
  have two : 2 • (Point.some x y h)=0 ↔ y=E.negY x y := by
    constructor
    · intro e; by_contra n; rw [two_nsmul,Point.add_self_of_Y_ne n] at e
      exact Point.some_ne_zero _ e
    · intro e; rw [two_nsmul,Point.add_self_of_Y_eq e]
  rw [two]; have eq := (equation_iff ..).mp h.1
  cases b <;> simp only [W, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul,
    neg_mul, negY, sub_zero, f, eval_add, eval_ofNat, eval_neg, eval_mul, eval_X, eval_pow, E]
    at eq ⊢ <;> constructor
  all_goals intro k
  all_goals first
    | (have yy : y= -1/2 := by apply (eq_div_iff (two_ne_zero)).mpr; linear_combination k
       refine ⟨yy,?_⟩; rw [yy] at eq; linear_combination -8*eq)
    | (rw [k.1]; ring)
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] (b : Bool) : (f R b).natDegree=3 := by
  cases b <;> simp only [f] <;> compute_degree!
private local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private lemma irr (b : Bool) : Irreducible (f ℚ b) := by
  have ir : Irreducible (f (ZMod 3) b) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [deg]; decide
    · intro x
      cases b <;> simp only [IsRoot.def,f,eval_add,eval_neg,eval_mul,eval_pow,eval_X,
        eval_ofNat] <;> fin_cases x <;> decide +kernel
  have mo : (f ℤ b).Monic := by cases b <;> simp only [f] <;> monicity!
  have z : Irreducible (f ℤ b) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mo
    cases b <;> simpa [f,map_ofNat] using ir
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mo.isPrimitive).mp z
  cases b <;> simpa [f,map_ofNat] using h
private def A0 : Poly :=
  2 + (-4)*X + 1*X^3
private lemma A0Deg : A0.natDegree=3 := by unfold A0; compute_degree!
private lemma A0Lead : A0.coeff 3=1 := by
  norm_num [A0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def A1 : Poly :=
  (-4) + 3*X^2
private lemma A1Deg : A1.natDegree=2 := by unfold A1; compute_degree!
private lemma A1Lead : A1.coeff 2=3 := by
  norm_num [A1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def A2 : Poly :=
  3 + (-4)*X
private lemma A2Deg : A2.natDegree=1 := by unfold A2; compute_degree!
private lemma A2Lead : A2.coeff 1=(-4:ℚ) := by
  norm_num [A2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def A3 : Poly :=
  (-1)
private lemma A3Deg : A3.natDegree=0 := by unfold A3; compute_degree!
private lemma A3Lead : A3.coeff 0=(-1:ℚ) := by
  norm_num [A3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma AR2 : A2.resultant A3 1 0=(-1:ℚ) := by
  rw [Polynomial.resultant_zero_right_deg,A3Lead]; norm_num
private def AQ1 : Poly := C (-9/16:ℚ) + C (-3/4:ℚ)*X
private lemma AR1 : A1.resultant A2 2 1=(-37:ℚ) := by
  have h : A1=C (37/16:ℚ)*A3+A2*AQ1 := by
    apply Polynomial.funext; intro x; norm_num [A1,A2,AQ1,A3,eval_ofNat]; ring
  have qd0 : AQ1.natDegree≤1 := by unfold AQ1; compute_degree
  have qd : AQ1.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq A2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq A3Deg),
    A2Lead,Polynomial.resultant_comm A3 A2 0 1,AR2]; norm_num
private def AQ0 : Poly := C (1/3:ℚ)*X
private lemma AR0 : A0.resultant A1 3 2=(-148:ℚ) := by
  have h : A0=C (2/3:ℚ)*A2+A1*AQ0 := by
    apply Polynomial.funext; intro x; norm_num [A0,A1,AQ0,A2,eval_ofNat]; ring
  have qd0 : AQ0.natDegree≤1 := by unfold AQ0; compute_degree
  have qd : AQ0.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq A1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq A2Deg),
    A1Lead,Polynomial.resultant_comm A2 A1 1 2,AR1]; norm_num
private lemma ADer : A0.derivative=A1 := by
  simp [A0,A1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]
private lemma ADisc : A0.discr=148 := by
  have pos : 0<A0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [A0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [A0Deg,ADer,show 3-1=2 by decide,AR0,Polynomial.leadingCoeff,A0Deg,A0Lead] at h
  norm_num at h ⊢; linarith
private lemma ASep : A0.Separable := by
  change IsCoprime A0 A0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := A0Deg; rw [e] at h; simp at h),h⟩
  change A0.resultant A0.derivative A0.natDegree A0.derivative.natDegree=0 at z
  rw [A0Deg,ADer,A1Deg,AR0] at z; norm_num at z
private lemma discrA : (f ℚ false).discr=148 := by
  rw [show f ℚ false=A0 by unfold f A0; ring]; exact ADisc
private def B0 : Poly :=
  50 + (-28)*X + 1*X^3
private lemma B0Deg : B0.natDegree=3 := by unfold B0; compute_degree!
private lemma B0Lead : B0.coeff 3=1 := by
  norm_num [B0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def B1 : Poly :=
  (-28) + 3*X^2
private lemma B1Deg : B1.natDegree=2 := by unfold B1; compute_degree!
private lemma B1Lead : B1.coeff 2=3 := by
  norm_num [B1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def B2 : Poly :=
  75 + (-28)*X
private lemma B2Deg : B2.natDegree=1 := by unfold B2; compute_degree!
private lemma B2Lead : B2.coeff 1=(-28:ℚ) := by
  norm_num [B2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def B3 : Poly :=
  (-1)
private lemma B3Deg : B3.natDegree=0 := by unfold B3; compute_degree!
private lemma B3Lead : B3.coeff 0=(-1:ℚ) := by
  norm_num [B3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma BR2 : B2.resultant B3 1 0=(-1:ℚ) := by
  rw [Polynomial.resultant_zero_right_deg,B3Lead]; norm_num
private def BQ1 : Poly := C (-225/784:ℚ) + C (-3/28:ℚ)*X
private lemma BR1 : B1.resultant B2 2 1=(-5077:ℚ) := by
  have h : B1=C (5077/784:ℚ)*B3+B2*BQ1 := by
    apply Polynomial.funext; intro x; norm_num [B1,B2,BQ1,B3,eval_ofNat]; ring
  have qd0 : BQ1.natDegree≤1 := by unfold BQ1; compute_degree
  have qd : BQ1.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq B2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq B3Deg),
    B2Lead,Polynomial.resultant_comm B3 B2 0 1,BR2]; norm_num
private def BQ0 : Poly := C (1/3:ℚ)*X
private lemma BR0 : B0.resultant B1 3 2=(-20308:ℚ) := by
  have h : B0=C (2/3:ℚ)*B2+B1*BQ0 := by
    apply Polynomial.funext; intro x; norm_num [B0,B1,BQ0,B2,eval_ofNat]; ring
  have qd0 : BQ0.natDegree≤1 := by unfold BQ0; compute_degree
  have qd : BQ0.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq B1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq B2Deg),
    B1Lead,Polynomial.resultant_comm B2 B1 1 2,BR1]; norm_num
private lemma BDer : B0.derivative=B1 := by
  simp [B0,B1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]
private lemma BDisc : B0.discr=20308 := by
  have pos : 0<B0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [B0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [B0Deg,BDer,show 3-1=2 by decide,BR0,Polynomial.leadingCoeff,B0Deg,B0Lead] at h
  norm_num at h ⊢; linarith
private lemma BSep : B0.Separable := by
  change IsCoprime B0 B0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := B0Deg; rw [e] at h; simp at h),h⟩
  change B0.resultant B0.derivative B0.natDegree B0.derivative.natDegree=0 at z
  rw [B0Deg,BDer,B1Deg,BR0] at z; norm_num at z
private lemma discrB : (f ℚ true).discr=20308 := by
  rw [show f ℚ true=B0 by unfold f B0; ring]; exact BDisc
/-- Point count including infinity on an integral model reduced at the given prime. -/
public def count (p : ℕ) [NeZero p] (b : Bool) := 1 + (Finset.univ.filter (fun z : ZMod p×ZMod
    p => z.2^2+z.2=z.1^3+(W (ZMod p) b).a₄*z.1+(W (ZMod p) b).a₆)).card
private def rc (n : ℕ) (b : Bool) := (Finset.univ.filter (fun z : ZMod (n+1) => evalF b z=0)).card
/-- The two numbers of rational roots at p, for p positive. -/
public def counts (p : ℕ) := (rc (p-1) false,rc (p-1) true)
/-- Least good odd prime through 137 giving a prescribed pair. -/
public def first (v : ℕ × ℕ) := ((List.range 138).filter (fun p => decide (2<p ∧ p.Prime ∧ p ≠ 37 ∧
    p≠5077))).find? (fun p => decide (counts p=v))
public abbrev S := Equiv.Perm (Fin 3)
public abbrev C := AlgebraicClosure ℚ
private def fixed (x : S) := (Finset.univ.filter (fun i => x i=i)).card
private local instance splits (b : Bool) : Fact (((f ℚ b).map (algebraMap ℚ C)).Splits) :=
    ⟨IsAlgClosed.splits _⟩
private def action (b : Bool) : (f ℚ b).Gal →* S :=
  let e := Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree (K:=C) (irr b).separable
    (IsAlgClosed.splits _)).trans (deg ℚ b))
  e.permCongrHom.toMonoidHom.comp (Gal.galActionHom (f ℚ b) C)
private lemma actionInj (b : Bool) : Function.Injective (action b) :=
  Equiv.permCongrHom _ |>.injective.comp (Gal.galActionHom_injective ..)
public abbrev both := (f ℚ false)*(f ℚ true)
private def rho : both.Gal →* S×S := ((action false).prodMap (action true)).comp
    (Gal.restrictProd _ _)
private lemma faithful : Function.Injective rho := (Prod.map_injective.mpr ⟨actionInj false,
    actionInj true⟩).comp (Gal.restrictProd_injective ..)
/-- Frobenius factorization for the action on the roots of the two integral cubics. -/
public def Frobenius := ∀ p : ℕ,p.Prime → 2<p → p≠37 → p≠5077 → ∃ g : both.Gal,(fixed
    (rho g).1,fixed (rho g).2)=counts p
private lemma generate (H : Subgroup S) (s c : S) (hs : s ∈ H) (hc : c ∈ H) (s1 : fixed s = 1)
    (c0 : fixed c = 0) : H = ⊤ := by
  have cert : ∀ s c x : S,fixed s=1 → fixed c=0 → x=1 ∨ x=s ∨ x=c ∨ x=c*c ∨ x=s*c ∨ x=s*(c*c) := by
    decide +kernel
  apply top_unique; intro x _; rcases cert s c x s1 c0 with e|e|e|e|e|e <;> rw [e]
  · exact H.one_mem
  · exact hs
  · exact hc
  · exact H.mul_mem hc hc
  · exact H.mul_mem hs hc
  · exact H.mul_mem hs (H.mul_mem hc hc)
private lemma allImage (F : Frobenius) : Function.Surjective rho := by
  let H := rho.range
  have found (p : ℕ) (v : ℕ×ℕ) (prime : p.Prime) (odd : 2<p) (a : p≠37) (b : p≠5077)
    (e : counts p=v) : ∃ z∈H,(fixed z.1,fixed z.2)=v := by
    obtain ⟨g,h⟩ := F p prime odd a b; exact ⟨_,⟨g,rfl⟩,h.trans e⟩
  have id3 : ∀ s : S,fixed s=3 → s=1 := by decide +kernel
  obtain ⟨⟨a0,b0⟩,h0,e0⟩ := found 61 (1,3) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨u0,v0⟩ := Prod.mk.inj e0
  obtain rfl := id3 b0 v0
  obtain ⟨⟨a1,b1⟩,h1,e1⟩ := found 7 (0,3) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨u1,v1⟩ := Prod.mk.inj e1
  obtain rfl := id3 b1 v1
  obtain ⟨⟨a2,b2⟩,h2,e2⟩ := found 67 (3,1) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨u2,v2⟩ := Prod.mk.inj e2
  obtain rfl := id3 a2 u2
  obtain ⟨⟨a3,b3⟩,h3,e3⟩ := found 137 (3,0) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨u3,v3⟩ := Prod.mk.inj e3
  obtain rfl := id3 a3 u3
  have left := generate (H.comap (MonoidHom.inl S S)) a0 a1 h0 h1 u0 u1
  have right := generate (H.comap (MonoidHom.inr S S)) b2 b3 h2 h3 v2 v3
  rintro ⟨x,y⟩; have hx : x∈H.comap (MonoidHom.inl S S) := left ▸ Subgroup.mem_top _
  have hy : y∈H.comap (MonoidHom.inr S S) := right ▸ Subgroup.mem_top _
  have h := H.mul_mem hx hy; change (x,y)∈H; simpa using h
/-- The splitting field of one cubic inside the common algebraic closure. -/
public def K (b : Bool) := IntermediateField.adjoin ℚ ((f ℚ b).rootSet C)
private lemma composite (F : Frobenius) : Module.finrank ℚ both.SplittingField=36 ∧
    (K false).LinearDisjoint (K true) ∧ Module.finrank ℚ (K false)=6 ∧ Module.finrank ℚ
      (K true)=6 := by
  let e := MulEquiv.ofBijective rho ⟨faithful,allImage F⟩
  have cardS : Nat.card S=6 := by rw [Nat.card_perm,Nat.card_fin]; decide
  have cop : IsCoprime (f ℚ false) (f ℚ true) := by
    refine ⟨Polynomial.C (1/2:ℚ)-Polynomial.C (1/48:ℚ)*(X^2+2*X),Polynomial.C (1/48:ℚ)*(X^2+2*X),?_⟩
    apply Polynomial.funext; intro z; norm_num [f,eval_ofNat]; ring
  have sep := (irr false).separable.mul (irr true).separable cop
  have h : Module.finrank ℚ both.SplittingField=36 := by
    rw [←Gal.card_of_separable sep]
    exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_prod,cardS])
  have split (f : Poly) : f.IsSplittingField ℚ (IntermediateField.adjoin ℚ (f.rootSet C)) :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have rank (f : Poly) : Module.finrank ℚ (IntermediateField.adjoin ℚ
    (f.rootSet C))=Module.finrank ℚ f.SplittingField := by
    let := split f; exact (IsSplittingField.algEquiv _ f).toLinearEquiv.finrank_eq
  have bd (b : Bool) : Module.finrank ℚ (K b)≤6 := by
    rw [K,rank,←Gal.card_of_separable (irr b).separable,←cardS]
    exact Nat.card_le_card_of_injective _ (actionInj b)
  have nz := mul_ne_zero (irr false).ne_zero (irr true).ne_zero
  have sup : K false ⊔ K true=IntermediateField.adjoin ℚ (both.rootSet C) := by
    classical
    rw [K,K,←IntermediateField.adjoin_union]; congr 1
    simp only [both,Polynomial.rootSet_def,aroots_mul nz,Multiset.toFinset_add,Finset.coe_union]
  have total : Module.finrank ℚ ↥(K false ⊔ K true)=36 := by rw [sup,rank,h]
  have finiteK (b : Bool) : FiniteDimensional ℚ (K b) := by
    unfold K; let := split (f ℚ b); exact IsSplittingField.finiteDimensional _ (f ℚ b)
  let := finiteK false; let := finiteK true
  have lo := IntermediateField.finrank_sup_le (K false) (K true); rw [total] at lo
  have bound := Nat.mul_le_mul (bd false) (bd true)
  have prod : Module.finrank ℚ (K false)*Module.finrank ℚ (K true)=36 := by omega
  have a := bd false; have b := bd true
  refine ⟨h,IntermediateField.LinearDisjoint.of_finrank_sup (total.trans prod.symm),?_,?_⟩
  · nlinarith [Nat.mul_le_mul_left (Module.finrank ℚ (K false)) b]
  · nlinarith [Nat.mul_le_mul_right (Module.finrank ℚ (K true)) a]
end
end TwoFields
open TwoFields

/-- **Disjoint two-division fields for the curves of conductors 37 and 5077.**
The integral models y²+y=x³−x and y²+y=x³−7x+6 agree modulo 2 and 3, with 5 and 7 points
there. At 5 their point counts are 8 and 10. Nonidentity two-torsion has y=−1/2; setting
z=2x gives f=z³−4z+2 and g=z³−28z+50. Both cubics are Eisenstein at 2, and have no root
modulo 3 either. The polynomial discriminants are 4·37 and 4·5077.

For the rational root counts of f and g, the pairs (0,0),(1,1),(0,3),(0,1),(1,0),(1,3),
(3,1),(3,3),(3,0) first occur at good odd primes 3,5,7,11,19,61,67,107,137 respectively.
Use the standard Frobenius factorization theorem to identify these counts with fixed roots.
At 61 and 7 the second action is trivial and the first gives a transposition and a three-cycle;
at 67 and 137 the factors reverse. Thus the joint action is the full product S₃×S₃. The two
splitting fields have degree six, their compositum has degree 36, and they are linearly disjoint.

Source: B. H. Gross, *Lectures on the Conjecture of Birch and Swinnerton-Dyer*,
[Lecture 2 §6, pp. 19–20](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=21).
Gross compares the small reductions; the joint splitting-field calculation follows here. -/
public theorem disjoint_two_division_fields_for_the_curves_of_conductors_37_and_5077 :
    (∀ b,count 2 b=5 ∧ count 3 b=7) ∧ count 5 false=8 ∧ count 5 true=10 ∧
    (W ℚ false).Δ=37 ∧ (W ℚ true).Δ=5077 ∧ Irreducible (f ℚ false) ∧ Irreducible (f ℚ true) ∧
    (f ℚ false).discr=148 ∧ (f ℚ true).discr=20308 ∧
    (∀ (R : Type) [Field R] [CharZero R] [DecidableEq R] (b : Bool) (x y : R) (h :
      (W R b).toAffine.Nonsingular x y),
      2 • (WeierstrassCurve.Affine.Point.some x y h)=0 ↔ y= -1/2 ∧ (f R b).eval (2*x)=0) ∧
    [(0,0),(1,1),(0,3),(0,1),(1,0),(1,3),(3,1),(3,3),(3,0)].map first=([3,5,7,11,19,61,67,107,
      137]:List ℕ).map some ∧
    (Frobenius → Module.finrank ℚ both.SplittingField=36 ∧ (K false).LinearDisjoint (K true) ∧
      Module.finrank ℚ (K false)=6 ∧ Module.finrank ℚ (K true)=6) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    irr false,irr true,discrA,discrB,fun _ _ _ _ => roots,by decide +kernel,composite⟩
end MetaMathlibExt
