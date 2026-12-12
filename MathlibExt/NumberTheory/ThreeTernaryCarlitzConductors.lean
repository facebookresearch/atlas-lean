/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
namespace MetaMathlibExt
open Polynomial Algebra
open scoped Polynomial
private abbrev F := ZMod 3
private abbrev R := Polynomial F
private abbrev K := RatFunc F
private noncomputable abbrev πc (i : Fin 3) : R := if i=0 then X^2+1 else if i=1 then X-1 else X+1
private def dC (i : Fin 3) := if i=0 then 8 else 6
private noncomputable def cp (i : Fin 3) : R[X] :=
  let l := πc i
  if i=0 then X^8 + C ((X:R)*l)*X^2 + C l else
    X^6 + C (2*l)*X^4 + C (l^2)*X^2 + C l
private lemma cC (i : Fin 3) : Irreducible (πc i) := by
  fin_cases i
  · change Irreducible ((X^2+1) : R)
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by simp) (by simp),
      roots_eq_zero_iff_not_isRoot (by
        simpa using (monic_X_pow_add_C (1:F) (by decide : 2 ≠ 0)).ne_zero)]
    intro x; change ¬_ = 0; simp only [eval_add, eval_one, eval_pow, eval_X]; fin_cases x <;> decide
  · exact irreducible_X_sub_C (1:F)
  · simpa [πc] using irreducible_X_sub_C (-1:F)
private lemma cpData (i : Fin 3) : (cp i).Monic ∧ (cp i).natDegree=dC i ∧
    (cp i).IsEisensteinAt (Ideal.span {πc i}) := by
  have ir := cC i
  have deg (i : Fin 3) : IsMonicOfDegree (cp i) (dC i) := by
    by_cases h : i=0
    · simp only [cp,dC,ite_eq_left h]; apply IsMonicOfDegree.add_right _ (by simp)
      apply (isMonicOfDegree_X_pow R 8).add_right
      exact (natDegree_C_mul_le ..).trans_lt (by simp)
    · simp only [cp,dC,ite_eq_right h]; apply IsMonicOfDegree.add_right _ (by simp)
      apply IsMonicOfDegree.add_right _ ((natDegree_C_mul_le ..).trans_lt (by simp))
      apply (isMonicOfDegree_X_pow R 6).add_right
      exact (natDegree_C_mul_le ..).trans_lt (by simp)
  have mon := (deg i).2; have degi := (deg i).1
  refine ⟨mon,degi,?_,?_,?_⟩
  · rw [mon.leadingCoeff, Ideal.mem_span_singleton, ← isUnit_iff_dvd_one]; exact ir.not_isUnit
  · intro j hj; rw [degi] at hj
    by_cases h : i=0
    · subst i; change j < 8 at hj
      interval_cases j <;> simp only [cp, ite_true, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C,
        Ideal.mem_span_singleton] <;> norm_num [dvd_mul_left]
      exact dvd_mul_left _ _
    · simp [dC,h] at hj
      interval_cases j <;> simp only [cp,ite_eq_right h,coeff_add,coeff_C_mul,coeff_X_pow,
        coeff_C,Ideal.mem_span_singleton] <;> norm_num [sq, dvd_mul_left] <;> split <;>
        exact dvd_mul_left _ _
  · have eq : (cp i).coeff 0=πc i := by by_cases h : i=0 <;> simp [cp,h,coeff_X_pow]
    rw [eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]; intro h
    apply ir.not_isUnit; apply isUnit_iff_dvd_one.mpr
    apply (mul_dvd_mul_iff_left ir.ne_zero).mp; simpa only [pow_two,mul_one] using h
private noncomputable abbrev fC (i : Fin 3) := (cp i).map (algebraMap R K)
private lemma fieldData (i : Fin 3) :
    (fC i).Monic ∧ Irreducible (fC i) ∧ (fC i).natDegree=dC i := by
  obtain ⟨m,d,e⟩ := cpData i
  exact ⟨m.map _,(m.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    (e.irreducible ((Ideal.span_singleton_prime (cC i).ne_zero).mpr (cC i).prime) m.isPrimitive
      (by rw [d]; unfold dC; split <;> decide)), (m.natDegree_map _).trans d⟩
private abbrev V := F × F
private def aa (i : Fin 3) : F := if i=0 then 0 else if i=1 then 1 else -1
private def stepC (i : Fin 3) (v : V) : V := (-v.2,v.1-aa i*v.2)
private def gg (i : Fin 3) (v : V) : V := if i=2 then stepC i v else v+stepC i v
private def goodC (i : Fin 3) (v : V) := if i=0 then v≠0 else
  if i=1 then v.1+v.2≠0 else v.1-v.2≠0
private instance goodDec (i : Fin 3) (v : V) : Decidable (goodC i v) := by
  unfold goodC; split <;> (try split) <;> infer_instance
private lemma matrixFacts : ∀ (i : Fin 3) (v : V),
    stepC i (stepC i v) + (aa i) • stepC i v + v = 0 ∧
    (goodC i v ↔ (if i=0 then v≠0 else stepC i v + (if i=1 then (-1:F) else 1) • v ≠ 0)) ∧
    (goodC i v ↔ ∃ j : Fin (dC i), (gg i)^[j.val] ((1,0):V)=v) ∧
    (∀ j k : Fin (dC i), (gg i)^[j.val] ((1,0):V)=(gg i)^[k.val] ((1,0):V) → j=k) := by
  decide +kernel
private noncomputable abbrev tt : K := algebraMap R K (X : R)
private noncomputable abbrev incl (L : Type*) [Field L] [Algebra K L] : F →+* L :=
  (algebraMap K L).comp (algebraMap F K)
private noncomputable def action {L : Type*} [Field L] [Algebra K L] (x : L) :=
  x^3 + algebraMap K L tt*x
private noncomputable def label {L : Type*} [Field L] [Algebra K L] (x : L) (v : V) :=
  incl L v.1*x + incl L v.2*action x
private lemma rootCriterion (i : Fin 3) {L : Type*} [Field L] [Algebra K L] [CharP L 3] (x : L) :
    aeval x (fC i)=0 ↔
    action (action x) + incl L (aa i)*action x + x = 0 ∧
      (if i=0 then x≠0 else action x + (if i=1 then -1 else 1)*x ≠ 0) := by
  let T := algebraMap K L tt
  have nonzero : algebraMap K L (algebraMap R K (πc i)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (cC i).ne_zero)
  have h3 := CharP.cast_eq_zero L 3
  have cube (a b : L) : (a+b)^3=a^3+b^3 := add_pow_char ..
  fin_cases i
  · change aeval x (fC 0)=0 ↔ action (action x)+incl L 0*action x+x=0 ∧ x≠0
    have ev : aeval x (fC 0)=x^8 + T*(T^2+1)*x^2+(T^2+1) := by simp [fC,cp,πc,T,tt]
    rw [ev,map_zero,zero_mul,add_zero]
    have ne : T^2+1 ≠ 0 := by simpa [πc,T,tt] using nonzero
    have prod : action (action x)+x = x*(x^8+T*(T^2+1)*x^2+(T^2+1)) := by
      dsimp only [action]; rw [cube]; dsimp [T]; ring
    rw [prod,mul_eq_zero]; constructor
    · intro h; exact ⟨Or.inr h,fun ex => ne (by simpa [ex] using h)⟩
    · exact fun h => h.1.resolve_left h.2
  · let l := T-1; let y := x^3+l*x
    have ne : l ≠ 0 := by simpa [l,T,tt,πc] using nonzero
    have relation : action (action x)+action x+x = y*(y^2+l) := by
      change (x^3+T*x)^3+T*(x^3+T*x)+(x^3+T*x)+x=_
      have alt : y = (x^3+T*x) + (-x) := by dsimp [y,l]; ring
      rw [show y*(y^2+l)=y^3+l*y by ring]
      rw [alt, cube (x^3+T*x) (-x)]; dsimp [l]; linear_combination (norm := ring) (x^3+T*x)*h3
    have ev : aeval x (fC 1)=y^2+l := by
      have two : (algebraMap K L) ((algebraMap R K) 2) = (2:L) := by rw [map_ofNat,map_ofNat]
      simp [fC,cp,πc,y,l,T,tt,two]; ring
    have dy : action x + -1*x=y := by dsimp [y,l,action,T]; ring
    change aeval x (fC 1)=0 ↔ action (action x)+incl L 1*action x+x=0 ∧ action x + -1*x ≠ 0
    rw [ev,map_one,one_mul,relation,dy,mul_eq_zero]
    exact ⟨fun h => ⟨Or.inr h,fun ey => ne (by simpa [ey] using h)⟩,fun h => h.1.resolve_left h.2⟩
  · let l := T+1; let y := x^3+l*x
    have ne : l ≠ 0 := by simpa [l,T,tt,πc] using nonzero
    have relation : action (action x)-action x+x = y*(y^2+l) := by
      change (x^3+T*x)^3+T*(x^3+T*x)-(x^3+T*x)+x=_
      have alt : y = (x^3+T*x) + x := by dsimp [y,l]; ring
      rw [show y*(y^2+l)=y^3+l*y by ring,alt,cube (x^3+T*x) x]; dsimp [l]
      linear_combination (norm := ring) -(x^3+T*x)*h3
    have ev : aeval x (fC 2)=y^2+l := by
      have two : (algebraMap K L) ((algebraMap R K) 2) = (2:L) := by rw [map_ofNat,map_ofNat]
      simp [fC,cp,πc,y,l,T,tt,two]; ring
    have dy : action x + 1*x=y := by dsimp [y,l,action,T]; ring
    change aeval x (fC 2)=0 ↔ action (action x)+incl L (-1)*action x+x=0 ∧ action x + 1*x ≠ 0
    rw [ev,map_neg,map_one,neg_one_mul,← sub_eq_add_neg,relation,dy,mul_eq_zero]
    exact ⟨fun h => ⟨Or.inr h,fun ey => ne (by simpa [ey] using h)⟩,fun h => h.1.resolve_left h.2⟩
private lemma charRoot (L : Type*) [Field L] [Algebra K L] : CharP L 3 :=
  (incl L).charP_iff (incl L).injective 3 |>.mp inferInstance
private def gm (i : Fin 3) : V := if i=2 then (0,1) else (1,1)
private lemma unitFacts (i : Fin 3) : (∀ v : V, goodC i (gg i v) ↔ goodC i v) ∧
    goodC i (gm i) := (by decide +kernel : ∀ i : Fin 3,
    (∀ v : V, goodC i (gg i v) ↔ goodC i v) ∧ goodC i (gm i)) i
private lemma algData (i : Fin 3) {L : Type*} [Field L] [Algebra K L] [CharP L 3] (x : L)
    (hx : aeval x (fC i) = 0) :
    Function.Injective (label x) ∧ (∀ v : V, action (label x v) = label x (stepC i v)) ∧
    (∀ v : V, aeval (label x v) (fC i)=0 ↔ goodC i v) := by
  let φ := incl L
  have hxP := ((rootCriterion i x).mp hx).1
  have l0 : label x 0=0 := by simp [label]
  have la (v w : V) : label x (v+w)=label x v+label x w := by simp [label]; ring
  have ls (a : F) (v : V) : label x (a • v)=φ a*label x v := by simp [label,φ,smul_eq_mul]; ring
  have ln (v : V) : label x (-v) = -label x v := by simp [label]; ring
  have minEq : fC i=minpoly K x :=
    minpoly.eq_of_irreducible_of_monic (fieldData i).2.1 hx (fieldData i).1
  have vanish (v : V) (h : label x v=0) : v=0 := by
    let a : K := algebraMap F K v.1
    let b : K := algebraMap F K v.2
    let Q : K[X] := C b*X^3 + C (a+b*tt)*X
    have he : aeval x Q = 0 := by
      simpa [Q,label,action,incl,a,b,mul_add,add_mul,add_assoc,mul_assoc,add_comm,add_left_comm]
        using h
    have hd := minpoly.dvd K x he
    have lt : Q.natDegree < (fC i).natDegree := by
      rw [(fieldData i).2.2]; apply lt_of_le_of_lt (natDegree_add_le ..)
      apply max_lt <;> apply (natDegree_C_mul_le ..).trans_lt <;> simp only
          [natDegree_pow,natDegree_X,mul_one,dC] <;> split <;> decide
    have z : Q=0 := by by_contra nz; exact lt.not_ge (minEq ▸ natDegree_le_of_dvd hd nz)
    have eqb := congrArg (fun f : K[X] => f.coeff 3) z
    have eqa := congrArg (fun f : K[X] => f.coeff 1) z
    simp only [Q,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_zero] at eqb eqa
    norm_num at eqb eqa
    have ea : a=0 := by simpa only [eqb,zero_mul,add_zero] using eqa
    have a0 : v.1 = 0 := (algebraMap F K).injective (ea.trans (map_zero _).symm)
    have b0 : v.2 = 0 := (algebraMap F K).injective (eqb.trans (map_zero _).symm)
    exact Prod.ext a0 b0
  have inj : Function.Injective (label x) := by
    intro v w he
    have hh : v+-w=0 := vanish _ (by rw [la,ln,he,add_neg_cancel])
    simpa using eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hh : v-w=0)
  have cb (a : F) : (φ a)^3=φ a := by rw [← map_pow, ZMod.pow_card]
  have step (v : V) : action (label x v) = label x (stepC i v) := by
    change (φ v.1*x+φ v.2*action x)^3+algebraMap K L tt * (φ v.1*x+φ v.2*action x)=_
    rw [add_pow_char,mul_pow,mul_pow,cb,cb]; simp only [stepC,label,map_sub,map_neg,map_mul]
    change action x^3+algebraMap K L tt*action x + φ (aa i)*action x + x = 0 at hxP
    change _ = -φ v.2*x + (φ v.1-φ (aa i)*φ v.2)*action x
    linear_combination (norm := (dsimp [action]; ring)) φ v.2 * hxP
  refine ⟨inj,step,fun v => ?_⟩
  have kill : action (action (label x v))+φ (aa i)*action (label x v)+label x v=0 := by
    rw [step,step,← ls,← la,← la,(matrixFacts i v).1,l0]
  rw [rootCriterion, and_iff_right kill,(matrixFacts i v).2.1]
  by_cases h : i=0
  · simp only [h,ite_true,← l0,inj.ne_iff]
  · rw [ite_eq_right h,ite_eq_right h,step,← l0]; by_cases j : i=1
    · simp only [ite_eq_left j,← map_one φ,← map_neg,← ls,← la,inj.ne_iff]
    · simp only [ite_eq_right j,← map_one φ,← ls,← la,inj.ne_iff]
private lemma galoisData (i : Fin 3) {L : Type*} [Field L] [Algebra K L] (x : L)
    (hx : aeval x (fC i) = 0) (top : Algebra.adjoin K {x} = ⊤) :
    Module.finrank K L=dC i ∧ (fC i).IsSplittingField K L ∧
    (∀ v : V, aeval (label x v) (fC i)=0 ↔ goodC i v) ∧
    Nat.card (L ≃ₐ[K] L)=dC i ∧ ∃ σ : L ≃ₐ[K] L,
      σ x=label x (gm i) ∧ ∀ τ : L ≃ₐ[K] L, ∃ k : Fin (dC i), τ=σ^k.val := by
  classical
  have ch := charRoot L
  obtain ⟨inj,step,good⟩ := algData i x hx
  obtain ⟨mon,ir,deg⟩ := fieldData i
  have mini :=
    minpoly.eq_of_irreducible_of_monic ir hx mon
  let pb := PowerBasis.ofAdjoinEqTop (show IsIntegral K x from ⟨_,mon,hx⟩) top
  have fin := pb.finite
  have gen : pb.gen=x := rfl
  have rank : Module.finrank K L=dC i := by
    rw [pb.finrank,show pb.dim=(minpoly K x).natDegree from rfl, ← mini,deg]
  let ι (j : Fin (dC i)) : (fC i).rootSet L :=
    ⟨label x ((gg i)^[j.val] (1,0)), mon.mem_rootSet.mpr
      ((good _).mpr ((matrixFacts i _).2.2.1.mpr ⟨j,rfl⟩))⟩
  have ii : Function.Injective ι := fun a b h =>
    (matrixFacts i 0).2.2.2 a b (inj (congrArg Subtype.val h))
  have cards : Nat.card ((fC i).rootSet L)=dC i := by
    apply le_antisymm ((fC i).ncard_rootSet_le L |>.trans_eq deg)
    simpa using Nat.card_le_card_of_injective ι ii
  have onto : Function.Surjective ι := (Fintype.bijective_iff_injective_and_card ι).mpr ⟨ii,by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact cards.symm⟩ |>.surjective
  have split : (fC i).IsSplittingField K L := by
    constructor
    · apply splits_iff_card_roots.mpr; rw [mon.natDegree_map,deg]
      apply le_antisymm ((card_roots_map_le_natDegree ..).trans_eq deg)
      change dC i ≤ ((fC i).aroots L).card
      rw [← cards]; change ((fC i).rootSet L).ncard ≤ _
      rw [rootSet_def,Set.ncard_coe_finset]; exact Multiset.toFinset_card_le _
    · apply top_unique; rw [← top]; apply Algebra.adjoin_mono
      exact Set.singleton_subset_iff.mpr (mon.mem_rootSet.mpr hx)
  have hr : aeval (label x (gm i)) (minpoly K pb.gen)=0 := by
    rw [gen,← mini]; exact (good _).mpr (unitFacts i).2
  let h := pb.lift (label x (gm i)) hr
  let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective h ⟨h.injective,
    LinearMap.surjective_of_injective (f := h.toLinearMap) h.injective⟩
  have gx : σ x=label x (gm i) := pb.lift_gen _ hr
  have gstep (v : V) : σ (label x v)=label x (gg i v) := by
    have mc (a:F) : σ (incl L a) = incl L a := σ.commutes _
    have tx : σ (action x)=action (σ x) := by
      simp only [action,map_add,map_pow,map_mul,AlgEquiv.commutes]
    change σ (incl L v.1*x+incl L v.2*action x)=_
    rw [map_add,map_mul,map_mul,mc,mc,tx,gx,step]
    fin_cases i <;> simp [label,gm,gg,stepC,aa,incl] <;> ring
  have orbit (k : ℕ) : (σ^k) x = label x ((gg i)^[k] (1,0)) := by
    induction k with
    | zero => simp [label]
    | succ k ih => rw [pow_succ',Function.iterate_succ_apply',AlgEquiv.mul_apply,ih,gstep]
  have exts (τ υ : L ≃ₐ[K] L) (he : τ x=υ x) : τ=υ := by
    exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [gen] using he))
  have sur (τ : L ≃ₐ[K] L) : ∃ j : Fin (dC i), τ=σ^j.val := by
    have mem : τ x ∈ (fC i).rootSet L := mon.mem_rootSet.mpr (by
      exact (Polynomial.aeval_algHom_apply τ.toAlgHom x (fC i)).trans
        ((congrArg τ hx).trans (map_zero τ)))
    obtain ⟨j,hj⟩ := onto ⟨_,mem⟩
    exact ⟨j,exts _ _ ((congrArg Subtype.val hj).symm.trans (orbit j).symm)⟩
  have bij : Function.Bijective (fun j : Fin (dC i) => σ^j.val) := ⟨fun a b h => ii (Subtype.ext
    ((orbit a).symm.trans ((congrArg (fun g : L ≃ₐ[K] L => g x) h).trans (orbit b)))),
    fun τ => (sur τ).imp (fun _ h => h.symm)⟩
  refine ⟨rank,split,good,?_,σ,gx,sur⟩
  simpa using (Nat.card_congr (Equiv.ofBijective _ bij)).symm
local notation "𝕜₃" => RatFunc (ZMod 3)
local notation "𝔸₃" => Polynomial (ZMod 3)
/-- **Primitive division fields for three ternary Carlitz conductors.**
Over $\mathbb F_3(t)$ consider the action sending the indeterminate to the
additive polynomial $X^3+tX$. For $t^2+1$, the primitive division polynomial is
$X^8+t(t^2+1)X^2+t^2+1$. For each square of a linear factor $l=t-1,t+1$ it is
$(X^3+lX)^2+l$. These polynomials are Eisenstein at $t^2+1$, $t-1$ and $t+1$ respectively, hence
irreducible. A single primitive root generates the splitting field in each case. The nine residues
$a+bt$ ($a,b\in\mathbb F_3$) act on that root as $ax+b(x^3+tx)$ and give distinct torsion points.
The residues that are units are, respectively, the nonzero pairs, the pairs with $a+b\ne0$, and the
pairs with $a-b\ne0$. The three Galois groups have orders eight, six, six; automorphisms taking the
root to its image under $1+t,1+t,t$, respectively, generate them.
Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 5, Problem 7(g)–(i), p. 7,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet5.pdf#page=7>. The explicit primitive
polynomials and Galois generators are derived from the Carlitz action on pp. 6–7. -/
public theorem three_ternary_carlitz_primitive_division_fields (i : Fin 3) :
    letI _ternaryCarlitzPrime : Fact (Nat.Prime 3) := ⟨by decide⟩
    let t : 𝔸₃ := X
    let π := if i=0 then t^2+1 else if i=1 then t-1 else t+1
    let f : 𝔸₃[X] := if i=0 then X^8+C (t*π)*X^2+C π else X^6+C (2*π)*X^4+C (π^2)*X^2+C π
    let d := if i=0 then 8 else 6
    let g := f.map (algebraMap 𝔸₃ 𝕜₃)
    f.IsEisensteinAt (Ideal.span {π}) ∧ Irreducible g ∧ g.natDegree=d ∧
    ∀ (L : Type*) [Field L] [Algebra 𝕜₃ L] (x : L), aeval x g=0 → Algebra.adjoin 𝕜₃ {x}=⊤ →
      let C : (ZMod 3) →+* L := (algebraMap 𝕜₃ L).comp (algebraMap (ZMod 3) 𝕜₃)
      let T := algebraMap 𝕜₃ L (algebraMap 𝔸₃ 𝕜₃ t)
      let D (y : L) := y^3+T*y
      let P (v : (ZMod 3) × (ZMod 3)) := C v.1*x+C v.2*D x
      Module.finrank 𝕜₃ L=d ∧ g.IsSplittingField 𝕜₃ L ∧ Function.Injective P ∧
      (∀ v : (ZMod 3) × (ZMod 3), D (D (P v)) + C (if i=0 then 0 else if i=1 then 1 else
          -1)*D (P v)+P v=0) ∧
      (∀ v : (ZMod 3) × (ZMod 3), aeval (P v) g=0 ↔ if i=0 then v≠0 else
        if i=1 then v.1+v.2≠0 else v.1-v.2≠0) ∧
      Nat.card (L ≃ₐ[𝕜₃] L)=d ∧ ∃ σ : L ≃ₐ[𝕜₃] L, σ x=P (if i=2 then (0,1) else (1,1)) ∧
        ∀ τ : L ≃ₐ[𝕜₃] L, ∃ k : Fin d, τ=σ^k.val := by
  dsimp only
  refine ⟨(cpData i).2.2,(fieldData i).2.1,(fieldData i).2.2,?_⟩
  intro L instL instAlg x hx htop
  obtain ⟨rk,spl,good,card,gen⟩ := galoisData i x hx htop
  have ch := charRoot L
  obtain ⟨inj,step,_⟩ := algData i x hx
  refine ⟨rk,spl,inj,fun v => ?_,good,card,gen⟩
  have lin (a : F) (v w z : V) : label x (w + a • v + z)=
      label x w + incl L a * label x v + label x z := by simp [label, smul_eq_mul]; ring
  change action (action (label x v))+incl L (aa i)*action (label x v)+label x v=0
  rw [step,step,← lin,(matrixFacts i v).1]; simp [label]
end MetaMathlibExt
