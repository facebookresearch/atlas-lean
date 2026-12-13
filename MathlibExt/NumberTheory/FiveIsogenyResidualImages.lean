/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.FieldTheory.Fixed
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElevenIsogeny
open WeierstrassCurve WeierstrassCurve.Affine
local instance p5 : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable local instance decQbar : DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _
public abbrev F := ZMod 5
public abbrev Vec := Fin 2 → F
public abbrev GG := Field.absoluteGaloisGroup ℚ
public abbrev Action := GG →* (Vec ≃ₗ[F] Vec)
/-- The two rational models with discriminants −11 and −11⁵. -/
@[expose] public def W (b : Bool) : WeierstrassCurve ℚ :=
  if b then ⟨0,-1,1,-10,-20⟩ else ⟨0,-1,1,0,0⟩
private def ptX (b : Bool) : ℚ := if b then 5 else 0
private lemma on (b : Bool) : ((W b)⁄ℚ).Nonsingular (ptX b) (ptX b) := by
  let el : ((W b)⁄ℚ).IsElliptic := by
    apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr; cases b <;> decide +kernel
  rw [←Affine.equation_iff_nonsingular,equation_iff]; cases b <;> norm_num [W,ptX]
private noncomputable def P (b : Bool) : ((W b)⁄ℚ).Point := .some _ _ (on b)
private lemma multP (b : Bool) : addOrderOf (P b)=5 := by
  apply (addOrderOf_eq_iff (by decide : 0<5)).mpr; constructor
  · cases b <;> decide +kernel
  · intro n h hn; interval_cases n <;> cases b <;> decide +kernel
private noncomputable def vT (b : Bool) : torsionPts (W b) 5 :=
  ⟨Point.baseChange (W':=W b) ℚ (AlgebraicClosure ℚ) (P b),(mem_torsionPts_iff ..).mpr
    (by rw [←map_nsmul,←multP b,addOrderOf_nsmul_eq_zero,map_zero])⟩
private lemma tnz (b : Bool) : vT b≠0 := by
  intro h; have eq := congrArg Subtype.val h
  have e : P b=0 := Point.map_injective (W':=W b) (Algebra.ofId ℚ (AlgebraicClosure ℚ))
    (eq.trans (map_zero _).symm)
  have t := multP b; rw [e,addOrderOf_zero] at t; omega
private lemma fixed (b : Bool) (σ : GG) : galLinearMap (W b) 5 σ (vT b)=vT b := by
  apply Subtype.ext; exact Point.map_baseChange (W':=W b) (galAlgEquiv σ).toAlgHom _
/-- The normalized five-isogeny has this abscissa function away from its kernel. -/
public def abscissa {K : Type*} [Field K] (x : K) := x+1/x^2+2/(x-1)+1/(x-1)^2
/-- The derivative of the normalized abscissa. -/
public def deriv {K : Type*} [Field K] (x : K) := 1-2/x^3-2/(x-1)^2-2/(x-1)^3
private lemma quotientEq {K : Type*} [Field K] (x : K) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    deriv x^2*(4*x^3-4*x^2+1)=4*abscissa x^3-4*abscissa x^2-40*abscissa x-79 := by
  unfold deriv abscissa; field_simp [h0,sub_ne_zero.mpr h1]; ring
/-- The two reductions over the field of 31 elements. -/
@[expose] public def E31 (b : Bool) : WeierstrassCurve (ZMod 31) := if b then ⟨0,-1,1,-10,
    -20⟩ else ⟨0,-1,1,0,0⟩
private def solutions (b : Bool) := {v : ZMod 31 × ZMod 31 // (E31 b).toAffine.Equation v.1 v.2}
@[expose] public local instance p31 : Fact (Nat.Prime 31) := ⟨by decide⟩
@[expose] public local instance e31 (b : Bool) : (E31 b).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by cases b <;> decide +kernel))
private noncomputable def pt31 (b : Bool) (v : ZMod 31 × ZMod 31) (h :
    (E31 b).toAffine.Equation v.1 v.2) := Point.some _ _ (Affine.equation_iff_nonsingular.mp h)
private instance decOn31 (b : Bool) (v : ZMod 31 × ZMod 31) : Decidable
    ((E31 b).toAffine.Equation v.1 v.2) := by
  rw [equation_iff]; infer_instance
private def localEq (b : Bool) (x y : ZMod 31) := y^2+y=x^3-x^2+(if b then -10*x-20 else 0)
private instance decLocal (b : Bool) (x y : ZMod 31) : Decidable (localEq b x y) := by
  unfold localEq; infer_instance
private lemma localIff (b : Bool) (x y : ZMod 31) : (E31 b).toAffine.Equation x y ↔ localEq b
    x y := by
  rw [equation_iff]; cases b
  · change y^2+0*x*y+1*y=x^3+(-1)*x^2+0*x+0 ↔ y^2+y=x^3-x^2+0
    constructor <;> intro h <;> linear_combination h
  · change y^2+0*x*y+1*y=x^3+(-1)*x^2+(-10)*x+(-20) ↔ y^2+y=x^3-x^2+(-10*x-20)
    constructor <;> intro h <;> linear_combination h
private lemma count31 (b : Bool) : Nat.card (E31 b).toAffine.Point=25 := by
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one]
  have h : Nat.card {v : ZMod 31 × ZMod 31 // (E31 b).toAffine.Equation v.1 v.2}=
      Fintype.card {v : ZMod 31 × ZMod 31 // localEq b v.1 v.2} := by
    rw [←Nat.card_eq_fintype_card]; apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun z => localIff b z.1 z.2)
  rw [h]; cases b <;> decide +kernel
private lemma at31 : 5 • pt31 false (4,20) (by rw [equation_iff]; decide +kernel)=
    pt31 false (0,0) (by rw [equation_iff]; decide +kernel) := by decide +kernel
/-- The determinant of two vectors. -/
public def area (v w : Vec) := v 0*w 1-v 1*w 0
private abbrev mix (v w : Vec) (a d : F) := a • v+d • w
private lemma chart (v w : Vec) (h : area v w ≠ 0) (x : Vec) : ∃! z : F×F, mix v w z.1 z.2 = x := by
  let e := area v w
  use (area x w/e,area v x/e); constructor
  · ext i; change area x w/e * v i + area v x/e * w i=x i
    apply mul_right_cancel₀ (show e≠0 from h)
    field_simp [show e≠0 from h]; fin_cases i <;> dsimp [e,area] <;> ring
  · rintro ⟨a,b⟩ eq; subst x; apply Prod.ext
    · apply (eq_div_iff (show e≠0 from h)).mpr; dsimp [e,area,mix]; ring
    · apply (eq_div_iff (show e≠0 from h)).mpr; dsimp [e,area,mix]; ring
private lemma chooseW (v : Vec) (h : v ≠ 0) : ∃ w : Vec, area v w ≠ 0 := by
  exact (by decide +kernel : ∀ u : Vec,u≠0 → ∃ w : Vec,area u w≠0) v h
/-- The actual torsion action in any specified linear coordinates. -/
public def Coordinates (b : Bool) (r : Action) (e : torsionPts (W b) 5 ≃ₗ[F] Vec) :=
  ∀ g x,r g (e x)=e (galLinearMap (W b) 5 g x)
/-- Determinant character as measured by alternating area. -/
public def Determinant (r : Action) (χ : GG →* Fˣ) := ∀ g v w,area (r g v) (r g w)=(χ g:F)*area v w
/-- The upper triangular coefficients occurring in the chosen basis. -/
public def Occurs (r : Action) (v w : Vec) (a : F) (d : Fˣ) := ∃ σ : GG,r σ v=v ∧ r σ w=mix v w a d
private lemma imgData (r : Action) (χ : GG →* Fˣ) (det : Determinant r χ) (v w : Vec)
    (basis : area v w ≠ 0) (fix : ∀ σ, r σ v = v) (g : GG) : ∃ a, r g w = mix v w a (χ g) := by
  obtain ⟨⟨a,d⟩,eq,_⟩ := chart v w basis (r g w); refine ⟨a,?_⟩
  have t := det g v w; rw [fix,←eq] at t
  have m : area v (mix v w a d)=d*area v w := by dsimp [mix,area]; ring
  rw [m] at t; have e := mul_right_cancel₀ basis t; rw [←e]; exact eq.symm
private lemma equalOnFrame {r : Action} {v w : Vec} (basis : area v w ≠ 0) (fix : ∀ σ, r σ v = v)
    (g t : GG) (gw : r g w = r t w) : r g = r t := by
  ext x; obtain ⟨⟨a,b⟩,rfl,_⟩ := chart v w basis x; simp only [mix,map_add,map_smul,fix,gw]
private lemma allUpper (r : Action) (χ : GG →* Fˣ) (sur : Function.Surjective χ)
    (det : Determinant r χ) (v w : Vec) (basis : area v w ≠ 0) (fix : ∀ g, r g v = v)
    (g : GG) (one : χ g = 1) (non : r g ≠ 1) : ∀ a d, Occurs r v w a d := by
  obtain ⟨b,gb⟩ := imgData r χ det v w basis fix g; rw [one] at gb
  change r g w=b • v+(1:F) • w at gb; rw [one_smul] at gb
  have bn : b≠0 := by
    rintro rfl; simp only [zero_smul,zero_add] at gb; apply non
    rw [←map_one r]; apply equalOnFrame basis fix; simpa using gb
  have gp (i : ℕ) : r (g^i) w=((i:F)*b) • v+w := by
    induction i with
    | zero => simp
    | succ i h => rw [pow_succ',map_mul,mul_apply_eq_comp,h,map_add,map_smul,fix,gb]
                  push_cast; module
  intro a d; obtain ⟨t,dv⟩ := sur d; obtain ⟨c,tc⟩ := imgData r χ det v w basis fix t
  let k := ((a-c)/b).val; refine ⟨t*g^k,fix _,?_⟩
  rw [map_mul,mul_apply_eq_comp,gp,map_add,map_smul,fix,tc,dv]
  change ((((k:F)*b) • v) + (c • v+(d:F) • w))=_
  have eq : (k:F)*b=a-c := by dsimp [k]; rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ bn]
  rw [eq]; unfold mix; module

private def positions (r : Action) (v w : Vec) := {z : F×Fˣ // Occurs r v w z.1 z.2}
private lemma posEquiv (r : Action) (χ : GG →* Fˣ) (det : Determinant r χ) (v w : Vec)
    (basis : area v w ≠ 0) (fix : ∀ g, r g v = v) : Nonempty (r.range ≃ positions r v w) := by
  classical
  let f (z : positions r v w) : r.range := ⟨r z.prop.choose,⟨_,rfl⟩⟩
  refine ⟨(Equiv.ofBijective f ⟨?_,?_⟩).symm⟩
  · intro a b h
    have eq := congrArg (fun M : r.range => M.val w) h
    have ea := a.prop.choose_spec.2; have eb := b.prop.choose_spec.2
    change r a.prop.choose w=r b.prop.choose w at eq; rw [ea,eb] at eq
    obtain ⟨z,_,unique⟩ := chart _ _ basis (mix v w b.val.1 b.val.2)
    have e := (unique (a.val.1,(a.val.2:F)) eq).trans (unique (b.val.1,(b.val.2:F)) rfl).symm
    exact Subtype.ext (Prod.ext (congrArg (fun q : F×F => q.1) e) (Units.ext (congrArg
      (fun q : F×F => q.2) e)))
  · rintro ⟨_,g,rfl⟩; obtain ⟨a,d⟩ := imgData r χ det v w basis fix g
    let z : positions r v w := ⟨(a,χ g),g,fix g,d⟩; use z; apply Subtype.ext
    exact equalOnFrame basis fix _ _ (z.prop.choose_spec.2.trans d.symm)
private lemma fullSize (r : Action) (χ : GG →* Fˣ) (det : Determinant r χ) (v w : Vec)
    (basis : area v w ≠ 0) (fix : ∀ g, r g v = v) (ok : ∀ a d, Occurs r v w a d) : Nat.card
      r.range=20 := by
  let g : positions r v w ≃ F×Fˣ := {
    toFun := Subtype.val
    invFun := fun z => ⟨z,ok ..⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr (posEquiv r χ det v w basis fix).some,Nat.card_congr g,
    Nat.card_eq_fintype_card]; decide +kernel
private lemma splitSize (r : Action) (χ : GG →* Fˣ) (sur : Function.Surjective χ)
    (det : Determinant r χ) (v w : Vec) (nv : v ≠ 0) (nw : w ≠ 0) (fix : ∀ g, r g v = v)
    (cycl : ∀ g, r g w = (χ g : F) • w) : area v w ≠ 0 ∧ (∀ a d, Occurs r v w a d ↔ a = 0) ∧
      Nat.card r.range=4 := by
  have basis : area v w≠0 := by
    intro h; have par := (by decide +kernel : ∀ x y : Vec,x≠0 → y≠0 → area x y=0 → ∃ c : F,
      y=c • x) v w nv nw h
    obtain ⟨c,e⟩ := par; let two := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
    obtain ⟨g,t⟩ := sur two; have z := cycl g; rw [e,map_smul,fix,t] at z
    have zz : (2:F) • w=w := by rw [e]; exact z.symm
    have key := (by decide +kernel : ∀ x : Vec,(2:F) • x=x → x=0) w zz; exact nw key
  have iff (a : F) (d : Fˣ) : Occurs r v w a d ↔ a=0 := by
    constructor
    · rintro ⟨s,_,e⟩; obtain ⟨z,_,u⟩ := chart _ _ basis (r s w)
      have eq := (u (a,(d:F)) e.symm).trans (u (0,(χ s:F)) (by simp [mix,cycl])).symm
      exact congrArg Prod.fst eq
    · rintro rfl; obtain ⟨s,hs⟩ := sur d; exact ⟨s,fix s,by simp [mix,cycl,hs]⟩
  let g : positions r v w ≃ Fˣ := {
    toFun := fun z => z.val.2
    invFun := fun d => ⟨(0,d),(iff _ _).mpr rfl⟩
    left_inv := fun z => Subtype.ext (Prod.ext ((iff ..).mp z.prop).symm rfl)
    right_inv := fun _ => rfl }
  refine ⟨basis,iff,?_⟩
  rw [Nat.card_congr (posEquiv r χ det v w basis fix).some,Nat.card_congr g,
    Nat.card_eq_fintype_card]; decide +kernel
/-- The field generated by the coordinates of the geometric points killed by five. -/
public noncomputable def divisionField (b : Bool) : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ {z | ∃ (x y : AlgebraicClosure ℚ) (on : ((W b)⁄(AlgebraicClosure
    ℚ)).Nonsingular x y),
    (5:ℕ) • Point.some x y on=0 ∧ (z=x ∨ z=y)}
private lemma localObstruction : Nat.card {u : (E31 false).toAffine.Point // (5:ℕ) • u=0}≠25 := by
  classical
  have ht : Nat.card {u : (E31 false).toAffine.Point // (5:ℕ) • u=0}<Nat.card
    (E31 false).toAffine.Point := by
    let ft := Fintype.ofFinite (E31 false).toAffine.Point
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_subtype_lt (x:=pt31 false (4,20) (by rw [equation_iff]; decide +kernel))
    intro eq; exact Point.some_ne_zero _ (at31.symm.trans eq)
  rw [count31] at ht; omega
private lemma targetKilled : ∀ z : (E31 true).toAffine.Point,(5:ℕ) • z=0 := by
  have all : ∀ x y : ZMod 31,if h : localEq true x y then
      (5:ℕ) • pt31 true (x,y) ((localIff true x y).mpr h)=0 else True := by decide +kernel
  intro P; cases P with
  | zero => exact nsmul_zero ..
  | some x y h =>
    have w := all x y; rw [dite_eq_left ((localIff true x y).mp h.1)] at w
    exact w

/-- The field generated by the fifth roots of unity. -/
public noncomputable def muField : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ {z : AlgebraicClosure ℚ | z^5=1}
/-- Good reduction identifies Frobenius-fixed geometric five-torsion with rational
  special-fiber five-torsion at 31. -/
public def ReductionAt31 (r : Action) (χ : GG →* Fˣ) := ∃ s : GG,χ s=1 ∧
  Nat.card {x : Vec // r s x=x}=Nat.card {u : (E31 false).toAffine.Point // (5:ℕ) • u=0}
/-- The dual-kernel injection given by the normalized Vélu quotient with rational kernel and
  the Weil pairing. -/
public def DualKernel (χ : GG →* Fˣ) := ∃ i : F →+ torsionPts (W true) 5,
  Function.Injective i ∧ ∀ g x,galLinearMap (W true) 5 g (i x)=i ((χ g:F)*x)
private lemma orders (r : Bool → Action) (e : (b : Bool) → torsionPts (W b) 5 ≃ₗ[F] Vec)
    (equ : ∀ b, Coordinates b (r b) (e b)) (χ : GG →* Fˣ) (sur : Function.Surjective χ)
    (det : ∀ b, Determinant (r b) χ) (red : ReductionAt31 (r false) χ) (dual : DualKernel χ) :
    (∃ v w,area v w≠0 ∧ (∀ a d,Occurs (r false) v w a d)) ∧
    (∃ v w,area v w≠0 ∧ (∀ a d,Occurs (r true) v w a d ↔ a=0)) ∧
    Nat.card (r false).range=20 ∧ Nat.card (r true).range=4 ∧ (r true).ker=χ.ker := by
  let v (b : Bool) := e b (vT b)
  have nv (b : Bool) : v b≠0 := fun z => tnz b ((e b).injective (z.trans (map_zero _).symm))
  have fx (b : Bool) (s : GG) : r b s (v b)=v b := by dsimp [v]; rw [equ b s,fixed]
  obtain ⟨w,areaW⟩ := chooseW _ (nv false); obtain ⟨s,cs,bc⟩ := red
  have non : r false s≠1 := by
    intro x; rw [x] at bc; change Nat.card {z : Vec // z=z}=_ at bc
    have sz : Nat.card {z : Vec // z=z}=25 := by rw [Nat.card_eq_fintype_card]; decide +kernel
    exact localObstruction (bc.symm.trans sz)
  have full := allUpper _ _ sur (det false) _ _ areaW (fx false) s cs non
  obtain ⟨i,inj,gal⟩ := dual; let u := e true (i 1)
  have nu : u≠0 := by
    intro z; have ie := (e true).injective (z.trans (map_zero _).symm)
    exact one_ne_zero (inj (ie.trans (map_zero _).symm))
  have cyc (g : GG) : r true g u=(χ g:F) • u := by
    dsimp [u]; rw [equ true g,gal,←map_smul]
    exact congrArg (e true) (by simpa only [smul_eq_mul] using ZMod.map_smul i (χ g:F) 1)
  obtain ⟨base,occ,size⟩ := splitSize _ _ sur (det true) _ _ (nv true) nu (fx true) cyc
  refine ⟨⟨_,_,areaW,full⟩,⟨_,_,base,occ⟩,fullSize _ _ (det false) _ _ areaW (fx false) full,
    size,?_⟩
  ext g; change r true g=1 ↔ χ g=1; constructor
  · intro gr; have h := cyc g; rw [gr] at h
    have t := (by decide +kernel : ∀ (c : F) (x : Vec), x≠0 → x=c • x → c=1) (χ g:F) u nu h
    exact Units.ext t
  · intro cg; rw [←map_one (r true)]; apply equalOnFrame base (fx true)
    rw [cyc,cg]; simp
private lemma cyclic31 : ∃ Q : (E31 false).toAffine.Point,addOrderOf Q=25 := by
  let Q := pt31 false (4,20) (by rw [equation_iff]; decide +kernel)
  refine ⟨Q,?_⟩; apply (addOrderOf_eq_iff (by decide : 0<25)).mpr
  constructor
  · decide +kernel
  · intro n hn pos; interval_cases n <;> decide +kernel
/-- The rational special fibers at 31 have group structures C₂₅ and C₅×C₅, respectively. -/
public def SpecialFibers := (∃ Q : (E31 false).toAffine.Point, addOrderOf Q = 25) ∧
    Nat.card (E31 false).toAffine.Point = 25 ∧ Nat.card (E31 true).toAffine.Point = 25 ∧
    ∀ Q : (E31 true).toAffine.Point,(5:ℕ) • Q=0
end ElevenIsogeny
open ElevenIsogeny

/-- **Two different mod-five images in the conductor-eleven isogeny class.**
Let A: y²+y=x³−x² and B: y²+y=x³−x²−10x−20. The point (0,0) on A and (5,5) on B
each have order five. Quotienting A by its rational order-five subgroup gives B:
X=x+1/x²+2/(x−1)+1/(x−1)² and 2Y+1=X′(x)(2y+1) away from x=0,1.
The poles are exactly at the abscissas of the four nonzero kernel points. At 31 both
reductions have 25 points; on A, five times (4,20) is (0,0), whereas multiplication
by five kills every point on B.

In suitable bases the two images are respectively the matrices
$\begin{pmatrix}1&b\\0&d\end{pmatrix}$, for every $b\in\mathbb F_5$ and $d\in\mathbb F_5^\times$,
and $\begin{pmatrix}1&0\\0&d\end{pmatrix}$ for every such $d$.
Both therefore have
semisimplification 1⊕χ₅, but the actual division fields have degrees 20 and 4. The
second is precisely ℚ(ζ₅). The inputs are the Weil determinant and cyclotomic
surjectivity, comparison at good reduction, the dual-kernel injection of μ₅ for the
Vélu quotient, and the Galois correspondence for division and cyclotomic fields.
Modularity identifies both curves with the form q∏(1−qᵐ)²(1−q¹¹ᵐ)², m≥1; it is not
used to compute the images. No classification of isogeny primes is needed here.

Source: Kenneth Ribet, *Galois representations and modular forms*,
[§3, pp. 5–7](https://arxiv.org/pdf/math/9503219#page=6) and
[§6, p. 13](https://arxiv.org/pdf/math/9503219#page=13). The exact images and the
comparison at 31 are computed here. -/
public theorem two_different_mod_five_images_in_the_conductor_eleven_isogeny_class
    (r : Bool → Action) (e : (b : Bool) → torsionPts (W b) 5 ≃ₗ[F] Vec)
    (equ : ∀ b, Coordinates b (r b) (e b)) (χ : GG →* Fˣ) (sur : Function.Surjective χ)
    (det : ∀ b, Determinant (r b) χ) (red : ReductionAt31 (r false) χ) (dual : DualKernel χ)
    (fields : ∀ b, divisionField b = IntermediateField.fixedField (r b).ker)
    (degree : ∀ b, Module.finrank ℚ (divisionField b) = Nat.card (r b).range)
    (cycl : muField = IntermediateField.fixedField χ.ker) :
    (∃ v w,area v w≠0 ∧ (∀ a d,Occurs (r false) v w a d)) ∧
    (∃ v w,area v w≠0 ∧ (∀ a d,Occurs (r true) v w a d ↔ a=0)) ∧
    Nat.card (r false).range=20 ∧ Nat.card (r true).range=4 ∧
    Module.finrank ℚ (divisionField false)=20 ∧ Module.finrank ℚ (divisionField true)=4 ∧
    divisionField true=muField ∧ (∀ x : ℚ,x≠0 → x≠1 →
      deriv x^2*(4*x^3-4*x^2+1)=4*abscissa x^3-4*abscissa x^2-40*abscissa x-79) ∧
    SpecialFibers := by
  obtain ⟨a,b,n,m,k⟩ := orders r e equ χ sur det red dual
  exact ⟨a,b,n,m,(degree false).trans n,(degree true).trans m,(fields true).trans
    (k ▸ cycl.symm),quotientEq,cyclic31,count31 false,count31 true,targetKilled⟩
end MetaMathlibExt
