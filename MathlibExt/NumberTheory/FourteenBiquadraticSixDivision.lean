/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourteenDivision
open WeierstrassCurve WeierstrassCurve.Affine IntermediateField
/-- The Eisenstein quadratic field in the six-division field. -/
public abbrev A := QuadraticAlgebra ℚ (-3) 0
public local instance aNon : Fact (¬IsSquare (-3:ℚ)) := ⟨by decide +kernel⟩
/-- The field obtained by adjoining the two square roots of −3 and −7. -/
public abbrev L := QuadraticAlgebra A (-7) 0
public local instance bNon : Fact (¬IsSquare (-7:A)) := ⟨by
  rintro ⟨⟨a,b⟩,h⟩
  have re := congrArg QuadraticAlgebra.re h
  have im := congrArg QuadraticAlgebra.im h
  change (-7:ℚ)=a*a+(-3)*b*b at re; change (0:ℚ)=a*b+b*a+0*b*b at im
  have eq : a*b=0 := by linarith
  rcases mul_eq_zero.mp eq with ha|hb
  · rw [ha] at re; exact (by decide +kernel : ¬IsSquare (7/3:ℚ)) ⟨b,by linear_combination -re/3⟩
  · rw [hb] at re; nlinarith [sq_nonneg a]⟩
/-- The generator with square −3. -/
@[expose] public def s : L := ⟨⟨0,1⟩,0⟩
/-- The generator with square −7. -/
@[expose] public def t : L := ⟨0,1⟩
/-- The conductor-fourteen equation y²+xy+y=x³+4x−6. -/
@[expose] public def W (K : Type*) [CommRing K] : Affine K := ⟨1,0,1,4,-6⟩
private abbrev G := (W L).Point
private def pt (x y : L) (h : (W L).Nonsingular x y) : G := Point.some x y h
private def T0 := pt 1 (-1) (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private def T1 := pt ((-5+7*t)/8) (-(1+(-5+7*t)/8)/2) (by
  rw [nonsingular_iff,equation_iff]; decide +kernel)
private def P := pt 2 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private def Q := pt (-1/3) (-1/3+14*s/9) (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private abbrev Ix := (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)
private noncomputable def mult (n : ℕ) [NeZero n] (x : G) (h : n • x = 0) : ZMod n →+ G where
  toFun i := i.val • x
  map_zero' := by simp
  map_add' i j := by
    rw [ZMod.val_add,←add_nsmul]; let z := i.val+j.val
    nth_rw 2 [show i.val+j.val=z%n+n*(z/n) from (Nat.mod_add_div z n).symm]
    rw [add_nsmul,mul_nsmul,h,nsmul_zero,add_zero]
private noncomputable def elt : Ix →+ G :=
  ((mult 2 T0 (by decide +kernel)).coprod (mult 2 T1 (by decide +kernel))).coprod
    ((mult 3 P (by decide +kernel)).coprod (mult 3 Q (by decide +kernel)))
private lemma inj : Function.Injective elt := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp; apply eq_bot_iff.mpr; intro u h
  change elt u=0 at h; exact (by decide +kernel : ∀ i : Ix, elt i=0 → i=0) u h
private lemma kill (i : Ix) : 6 • elt i=0 := by
  rw [←map_nsmul,show (6:ℕ) • i=0 from
    (by decide : ∀ j : Ix,(6:ℕ) • j=0) i,map_zero]
private abbrev Tor (n : ℕ) := Submodule.torsionBy ℤ G (n:ℤ)
/-- The two split residue primes provide faithful reduction on prime-to-p torsion. -/
public def Reduction := ∀ (p : ℕ) [Fact p.Prime], p = 37 ∨ p = 43 → ∀ n : ℕ,p.Coprime n →
    ∃ f : (Submodule.torsionBy ℤ (W L).Point (n:ℤ)) →+ (W (ZMod p)).Point,Function.Injective f
@[expose] public local instance p37 : Fact (Nat.Prime 37) := ⟨by decide⟩
@[expose] public local instance p43 : Fact (Nat.Prime 43) := ⟨by decide⟩
private lemma count (p : ℕ) [Fact p.Prime] (nd : (W (ZMod p)).Δ ≠ 0) :
    Nat.card (W (ZMod p)).Point=
      Fintype.card {v : ZMod p × ZMod p // v.2^2+v.1*v.2+v.2=v.1^3+4*v.1-6}+1 := by
  have el : (W (ZMod p)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr nd)
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]; congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [equation_iff]
  simp [W,sub_eq_add_neg]
private lemma n37 : Nat.card (W (ZMod 37)).Point=36 := by
  rw [count _ (by decide +kernel)]; decide +kernel
private lemma n43 : Nat.card (W (ZMod 43)).Point=36 := by
  rw [count _ (by decide +kernel)]; decide +kernel
private lemma no37 (red : Reduction) (x : G) (h : 37 • x = 0) : x=0 := by
  let t : Tor 37 := ⟨x,by rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; exact h⟩
  obtain ⟨f,i⟩ := red 43 (Or.inr rfl) 37 (by decide); let y := f t
  have hy : 37 • y=0 := by
    rw [show 37 • y=f (37 • t) from (map_nsmul ..).symm,
      show 37 • t=0 from Subtype.ext h,map_zero]
  have a := addOrderOf_dvd_of_nsmul_eq_zero hy; have b := addOrderOf_dvd_natCard y; rw [n43] at b
  have d : addOrderOf y=1 := Nat.eq_one_of_dvd_one (Nat.dvd_gcd a b)
  have e : y=0 := AddMonoid.addOrderOf_eq_one_iff.mp d
  exact congrArg Subtype.val (i (show f t=f 0 by rw [map_zero]; exact e))
private lemma exhaust (red : Reduction) (x : G) (h : IsOfFinAddOrder x) : ∃ i : Ix,elt i=x := by
  have cop : (37:ℕ).Coprime (addOrderOf x) := by
    apply (Nat.Prime.coprime_iff_not_dvd p37.out).mpr; rintro ⟨k,eq⟩
    have e : 37 • (k • x)=0 := by rw [←mul_nsmul,mul_comm,←eq,addOrderOf_nsmul_eq_zero]
    have dv := addOrderOf_dvd_of_nsmul_eq_zero (no37 red _ e)
    have n := h.addOrderOf_pos; have le := Nat.le_of_dvd (by omega : 0<k) dv; omega
  let n := 6*addOrderOf x
  obtain ⟨f,fi⟩ := red 37 (Or.inl rfl) n ((by decide : (37:ℕ).Coprime 6).mul_right cop)
  let g (i : Ix) : Tor n := ⟨elt i,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; change (6*addOrderOf x) • elt i=0
    rw [mul_nsmul,kill,nsmul_zero]⟩
  have gi : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
  have onto := (Nat.bijective_iff_injective_and_card (f:=f ∘ g)).mpr ⟨fi.comp gi,by simp [Ix,n37]⟩
  let y : Tor n := ⟨x,by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]
    change (6*addOrderOf x) • x=0
    rw [mul_comm,mul_nsmul,addOrderOf_nsmul_eq_zero,nsmul_zero]⟩
  obtain ⟨i,e⟩ := onto.2 (f y); exact ⟨i,congrArg Subtype.val (fi e)⟩

/-- The additional cyclic torsion factor beside the rational subgroup of order six. -/
@[expose] public def extra : Fin 5 → ℕ := ![1,2,3,1,6]
private local instance neExtra (k : Fin 5) : NeZero (extra k) :=
  ⟨(by decide : ∀ k : Fin 5,extra k≠0) k⟩
private abbrev D (k : Fin 5) := ZMod 6 × ZMod (extra k)
private def residue (m p : ℕ) [NeZero p] : ZMod m →+ ZMod p :=
  if h : p∣m then (ZMod.castHom h _).toAddMonoidHom else 0
private def includeD (k : Fin 5) : D k →+ Ix :=
  ((residue 6 2).prodMap (residue (extra k) 2)).prod ((residue 6 3).prodMap (residue (extra k) 3))
private lemma injectD (k : Fin 5) : Function.Injective (includeD k) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp; apply eq_bot_iff.mpr; intro j h
  exact (by decide +kernel : ∀ k : Fin 5,∀ j : D k,includeD k j=0 → j=0) k j h
private def mask (k : Fin 5) (x : L) := match k.val with
  | 0 => x.re.im=0 ∧ x.im.re=0 ∧ x.im.im=0
  | 1 => x.re.im=0 ∧ x.im.im=0
  | 2 => x.im.re=0 ∧ x.im.im=0
  | 3 => x.re.im=0 ∧ x.im.re=0
  | _ => True
private instance decMask (k : Fin 5) (x : L) : Decidable (mask k x) := by
  unfold mask; split <;> infer_instance
private def visible (k : Fin 5) : G → Prop
  | .zero => True
  | .some x y _ => mask k x ∧ mask k y
private instance decVis (k : Fin 5) (z : G) : Decidable (visible k z) := by
  cases z <;> unfold visible <;> infer_instance
private lemma columns (k : Fin 5) (i : Ix) : visible k (elt i) ↔ ∃ j : D k,includeD k j=i :=
  (by decide +kernel : ∀ k : Fin 5,∀ i : Ix, visible k (elt i) ↔ ∃ j : D k,includeD k j=i) k i
/-- The rational, √−7, √−3, √21 and biquadratic subfields, in that order. -/
public noncomputable def field (k : Fin 5) : IntermediateField ℚ L :=
  (![⊥,adjoin ℚ {t},adjoin ℚ {s},adjoin ℚ {s*t},⊤] : Fin 5 → IntermediateField ℚ L) k
private def flipS : L →+* L where
  toFun z := ⟨⟨z.re.re,-z.re.im⟩,⟨z.im.re,-z.im.im⟩⟩
  map_one' := by decide +kernel
  map_zero' := by decide +kernel
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp [show (7:A).im=0 by decide +kernel] <;> ring
private def flipT : L →+* L :=
  (QuadraticAlgebra.starAlgEquiv (R:=A) (a:=-7) (b:=0)).toRingEquiv.toRingHom
private def fixed (g : L →+* L) : IntermediateField ℚ L where
  __ := g.eqLocusField (RingHom.id L)
  algebraMap_mem' r := by change g (algebraMap ℚ L r)=algebraMap ℚ L r; simp
private lemma fixedCoord (k : Fin 5) (x : L) (hx : x ∈ field k) : mask k x := by
  have go (g : L →+* L) (a : L) (h : g a=a) (e : x∈adjoin ℚ {a}) : g x=x := by
    have sub : adjoin ℚ {a}≤fixed g := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h)
    exact sub e
  fin_cases k
  · obtain ⟨q,h⟩ := (IntermediateField.mem_bot.mp hx); obtain rfl := h.symm
    change (algebraMap ℚ L q).re.im=0 ∧ (algebraMap ℚ L q).im.re=0 ∧ (algebraMap ℚ L q).im.im=0
    simp
  · have e := go flipS t (by decide +kernel) hx
    have a := congrArg (fun z : L => z.re.im) e; have b := congrArg (fun z : L => z.im.im) e
    change -x.re.im=x.re.im at a; change -x.im.im=x.im.im at b; exact ⟨by linarith,by linarith⟩
  · have e := go flipT s (by decide +kernel) hx
    have a := congrArg (fun z : L => z.im.re) e; have b := congrArg (fun z : L => z.im.im) e
    change (-x.im).re=x.im.re at a; change (-x.im).im=x.im.im at b
    simp at a b; exact ⟨by linarith,by linarith⟩
  · have e := go (flipS.comp flipT) (s*t) (by decide +kernel) hx
    have a := congrArg (fun z : L => z.re.im) e; have b := congrArg (fun z : L => z.im.re) e
    obtain ⟨⟨u,v⟩,⟨c,d⟩⟩ := x
    simp [flipS,flipT] at a
    change -c=c at b; exact ⟨by linarith,by linarith⟩
  · trivial
private lemma coordinateMem (k : Fin 5) (x : L) (hx : mask k x) : x∈field k := by
  let c := algebraMap ℚ L; have dec : x=c x.re.re+c x.re.im*s+c x.im.re*t+c x.im.im*(s*t) := by
    obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := x; ext <;> simp [c,s,t]
  have qa (q : ℚ) : c q∈field k := (field k).algebraMap_mem q
  fin_cases k
  · obtain ⟨a,b,d⟩ := hx; rw [dec,a,b,d]; simp
  · obtain ⟨a,b⟩ := hx; rw [dec,a,b]; simp only [map_zero,zero_mul,add_zero]
    exact (adjoin ℚ {t}).add_mem ((adjoin ℚ {t}).algebraMap_mem _)
      ((adjoin ℚ {t}).mul_mem ((adjoin ℚ {t}).algebraMap_mem _) (mem_adjoin_simple_self ℚ t))
  · obtain ⟨a,b⟩ := hx; rw [dec,a,b]; simp only [map_zero,zero_mul,add_zero]
    exact (adjoin ℚ {s}).add_mem ((adjoin ℚ {s}).algebraMap_mem _)
      ((adjoin ℚ {s}).mul_mem ((adjoin ℚ {s}).algebraMap_mem _) (mem_adjoin_simple_self ℚ s))
  · obtain ⟨a,b⟩ := hx; rw [dec,a,b]; simp only [map_zero,zero_mul,add_zero]
    exact (adjoin ℚ {s*t}).add_mem ((adjoin ℚ {s*t}).algebraMap_mem _)
      ((adjoin ℚ {s*t}).mul_mem ((adjoin ℚ {s*t}).algebraMap_mem _)
        (mem_adjoin_simple_self ℚ (s*t)))
  · exact Set.mem_univ _
private abbrev model : WeierstrassCurve ℤ := W ℤ
private lemma sameW (K : Type*) [Field K] : model⁄K=W K := by ext <;> simp [model,W]
private def transport {K : Type*} [Field K] [DecidableEq K] {A B : Affine K}
    (e : A = B) : A.Point ≃+ B.Point := e ▸ AddEquiv.refl _
private lemma transportSome {K : Type*} [Field K] [DecidableEq K] {A B : Affine K}
    (e : A = B) (x y : K) (h : A.Nonsingular x y) :
    transport e (.some x y h)=.some x y (e ▸ h) := by subst B; rfl
private noncomputable def up (k : Fin 5) [DecidableEq (field k)] : (W (field k)).Point →+ G :=
  (transport (sameW L)).toAddMonoidHom.comp
    ((Point.map (W':=model) (field k).val.toRingHom.toIntAlgHom).comp
      (transport (sameW (field k)).symm).toAddMonoidHom)
private lemma upInj (k : Fin 5) [DecidableEq (field k)] : Function.Injective (up k) :=
  (transport (sameW L)).injective.comp
    ((Point.map_injective (W':=model) (field k).val.toRingHom.toIntAlgHom).comp
      (transport (sameW (field k)).symm).injective)
private lemma upSome (k : Fin 5) [DecidableEq (field k)] (x y : field k)
    (h : (W (field k)).Nonsingular x y) :
    ∃ h', up k (.some x y h)=.some (x:L) (y:L) h' := by
  simp only [up,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,transportSome,Point.map_some]
  generalize_proofs; exact ⟨by assumption,rfl⟩
private lemma rangeIff (k : Fin 5) [DecidableEq (field k)] (z : G) :
    z∈(up k).range ↔ visible k z := by
  constructor
  · rintro ⟨x,rfl⟩; cases x with
    | zero => rw [←Point.zero_def,map_zero]; trivial
    | some x y h =>
      obtain ⟨_,e⟩ := upSome k x y h; rw [e]
      exact ⟨fixedCoord _ _ x.prop,fixedCoord _ _ y.prop⟩
  · cases z with
    | zero => exact fun _ => ⟨0,map_zero _⟩
    | some x y h =>
      rintro ⟨vx,vy⟩
      let a : field k := ⟨x,coordinateMem k x vx⟩
      let b : field k := ⟨y,coordinateMem k y vy⟩
      have ns : (W (field k)).Nonsingular a b := by
        apply (equation_iff_nonsingular_of_Δ_ne_zero (by
          change (W (field k)).Δ≠0; norm_num [W,Δ,b₂,b₄,b₆,b₈])).mp
        rw [equation_iff]; apply (field k).val.injective
        simpa [W,a,b,map_ofNat,show ((4:field k):L)=4 by rfl,show ((6:field k):L)=6 by rfl]
          using (equation_iff ..).mp h.1
      exact ⟨.some a b ns,(upSome k a b ns).choose_spec⟩
private lemma group (red : Reduction) (k : Fin 5) [DecidableEq (field k)] :
    Nonempty (AddCommGroup.torsion (W (field k)).Point ≃+ D k) := by
  let h := (up k).comp (AddCommGroup.torsion (W (field k)).Point).subtype
  let g := elt.comp (includeD k)
  have gi : Function.Injective g :=  inj.comp (injectD k)
  have hi : Function.Injective h := (upInj k).comp Subtype.val_injective
  have eq : h.range=g.range := by
    ext z; constructor
    · rintro ⟨x,rfl⟩; have ht : IsOfFinAddOrder (h x) := by
        obtain ⟨n,pos,kill⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.prop
        apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr; refine ⟨n,pos,?_⟩
        change n • (up k x.val)=0; rw [←map_nsmul,kill,map_zero]
      obtain ⟨i,e⟩ := exhaust red (h x) ht
      have vis : visible k (elt i) := (rangeIff k _).mp ⟨x.val,e.symm⟩
      obtain ⟨j,hj⟩ := (columns k i).mp vis; exact ⟨j,(congrArg elt hj).trans e⟩
    · rintro ⟨j,rfl⟩; obtain ⟨x,hx⟩ := (rangeIff k _).mpr ((columns k _).mpr ⟨j,rfl⟩)
      have fin : IsOfFinAddOrder x := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨6,by decide,(upInj k) (by rw [map_nsmul,hx,kill,map_zero])⟩
      exact ⟨⟨x,fin⟩,hx⟩
  let mid : h.range ≃+ g.range := eq ▸ AddEquiv.refl _
  exact ⟨(AddMonoidHom.ofInjective hi).trans (mid.trans (AddMonoidHom.ofInjective gi).symm)⟩

private lemma allSpace : adjoin ℚ ({s,t}:Set L)=⊤ := by
  apply top_unique; intro x _; let F := adjoin ℚ ({s,t}:Set L)
  have hs : s∈F := subset_adjoin _ _ (by simp); have ht : t∈F := subset_adjoin _ _ (by simp)
  let c := algebraMap ℚ L
  have dec : x=c x.re.re+c x.re.im*s+c x.im.re*t+c x.im.im*(s*t) := by
    obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := x; ext <;> simp [c,s,t]
  rw [dec]
  exact F.add_mem (F.add_mem (F.add_mem (F.algebraMap_mem _) (F.mul_mem (F.algebraMap_mem _) hs))
    (F.mul_mem (F.algebraMap_mem _) ht)) (F.mul_mem (F.algebraMap_mem _) (F.mul_mem hs ht))
private lemma dim : Module.finrank ℚ L=4 := by
  let tower : IsScalarTower ℚ A L := IsScalarTower.of_algebraMap_eq (fun q => by simp)
  rw [←Module.finrank_mul_finrank ℚ A L,
    Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-3:ℚ) 0),
    Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-7:A) 0),Fintype.card_fin]
/-- The coordinate pair of a point, with infinity distinguished. -/
@[expose] public def affineCoords {K : Type*} [Field K] : (W K).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x,y)
public noncomputable local instance decClosure : DecidableEq (AlgebraicClosure L) :=
  Classical.decEq _
public noncomputable local instance decSub (k : Fin 5) : DecidableEq (field k) := Classical.decEq _
private lemma geom : ∀ z : (model⁄(AlgebraicClosure L)).Point, (6:ℕ) • z=0 →
    ∃ i : Ix, Point.map (W':=model) (algebraMap L (AlgebraicClosure L)).toIntAlgHom
      ((transport (sameW L).symm) (elt i))=z := by
  classical
  let K := AlgebraicClosure L
  let e := transport (sameW L).symm
  let j := Point.map (W':=model) (algebraMap L K).toIntAlgHom
  let N := Submodule.torsionBy ℤ (model⁄K).Point (6:ℤ)
  let f (i : Ix) : N := ⟨j (e (elt i)),by
    rw [Submodule.mem_torsionBy_iff]; change (6:ℕ) • j (e (elt i))=0
    rw [←map_nsmul,←map_nsmul,kill,map_zero,map_zero]⟩
  have fi : Function.Injective f := fun _ _ h => inj (e.injective
    (Point.map_injective (W':=model) (algebraMap L K).toIntAlgHom (congrArg Subtype.val h)))
  let Wq := model⁄ℚ
  have el : Wq.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by decide +kernel))
  have eq : Wq⁄K=model⁄K := by ext <;> simp [Wq,model,W]
  have co : Nat.card N=36 := by
    change Nat.card (Submodule.torsionBy ℤ (model⁄K).Point (6:ℤ))=36; rw [←eq]
    exact WeierstrassCurve.card_torsion_of_isAlgClosed Wq (n:=6) (by norm_num)
  have fn : Finite N := Nat.finite_of_card_ne_zero (by rw [co]; decide)
  have onto := (Nat.bijective_iff_injective_and_card (f:=f)).mpr ⟨fi,by simp [Ix,co]⟩
  intro z h; obtain ⟨i,e⟩ := onto.2 ⟨z,by rw [Submodule.mem_torsionBy_iff]; exact h⟩
  exact ⟨i,congrArg Subtype.val e⟩
private def rationalOver (F : IntermediateField ℚ L) (z : G) :=
  ∀ x y, affineCoords z=some (x,y) → x∈F ∧ y∈F
private lemma minFields (F : IntermediateField ℚ L) :
    ((∀ z : G,(2:ℕ) • z=0 → rationalOver F z) ↔ t∈F) ∧
    ((∀ z : G,(3:ℕ) • z=0 → rationalOver F z) ↔ s∈F) := by
  have subsets (n : ℕ) (hn : n∣6) (k : Fin 5) (h : field k≤F)
      (v : ∀ i : Ix,n • i=0 → visible k (elt i)) : ∀ z : G,n • z=0 → rationalOver F z := by
    intro z hz
    obtain ⟨m,hm⟩ := hn
    have killZ : (6:ℕ) • z=0 := by rw [hm,mul_nsmul,hz,nsmul_zero]
    let j := Point.map (W':=model) (algebraMap L (AlgebraicClosure L)).toIntAlgHom
    let e := transport (sameW L).symm
    obtain ⟨i,hi⟩ := geom (j (e z)) (by rw [←map_nsmul,←map_nsmul,killZ,map_zero,map_zero])
    have iz : elt i=z := e.injective (Point.map_injective (W':=model) _ hi); subst z
    have hi : n • i=0 := inj (by rw [map_nsmul,hz,map_zero]); have vis := v i hi
    intro x y he; generalize eq : elt i=P at vis he; cases P with
    | zero => contradiction
    | some a b hp =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨h (coordinateMem k _ vis.1),h (coordinateMem k _ vis.2)⟩
  constructor
  · constructor
    · intro h; have x := (h T1 (by decide +kernel) _ _ rfl).1
      have eq : t=(8*((-5+7*t)/8)+5)/7 := by ring
      rw [eq]
      exact F.div_mem (F.add_mem (F.mul_mem (F.natCast_mem 8) x) (F.natCast_mem 5))
        (F.natCast_mem 7)
    · intro h
      exact subsets 2 (by decide) 1 (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h))
        (by decide +kernel)
  · constructor
    · intro h; have y := (h Q (by decide +kernel) _ _ rfl).2
      have eq : s=(9*(-1/3+14*s/9)+3)/14 := by ring
      rw [eq]
      exact F.div_mem (F.add_mem (F.mul_mem (F.natCast_mem 9) y) (F.natCast_mem 3))
        (F.natCast_mem 14)
    · intro h
      exact subsets 3 (by decide) 2 (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h))
        (by decide +kernel)
/-- The four independent generators and the action of the two conjugations on them. -/
public def basisData : Prop :=
  let c (f : L →+* L) (p : G) := (affineCoords p).map (Prod.map f f)
  Function.Injective elt ∧ affineCoords T0=some (1,-1) ∧ affineCoords P=some (2,2) ∧
    affineCoords T1=some ((-5+7*t)/8,-(1+(-5+7*t)/8)/2) ∧
    affineCoords Q=some (-1/3,-1/3+14*s/9) ∧
    c flipT T0=affineCoords T0 ∧ c flipT T1=affineCoords (T0+T1) ∧
    c flipT P=affineCoords P ∧ c flipT Q=affineCoords Q ∧
    c flipS T0=affineCoords T0 ∧ c flipS T1=affineCoords T1 ∧
    c flipS P=affineCoords P ∧ c flipS Q=affineCoords (-Q)
private lemma basisCheck : basisData := by
  refine ⟨inj,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | decide +kernel
end FourteenDivision
open FourteenDivision WeierstrassCurve WeierstrassCurve.Affine IntermediateField Polynomial
attribute [local instance] aNon bNon p37 p43 decClosure decSub

/-- **Rational torsion over the five subfields of a six-division field.**
Let E be y²+xy+y=x³+4x−6 and put s²=−3, t²=−7, L=ℚ(s,t). With κ=2y+x+1 the equation reads
κ²=(x−1)(4x²+5x+23). The third division polynomial is (x−2)(3x+1)(x²+2x+13).
The two-torsion has basis (1,−1) and (u,−(u+1)/2), u=(−5+7t)/8. The three-torsion has
basis (2,2) and (−1/3,−1/3+14s/9). The nontrivial conjugation of t adds the first
order-two point to the second, while conjugating s negates the second order-three point.
Writing v=−1/3+14s/9 gives s=(9v+3)/14 and t=(8u+5)/7. All 36 points of order dividing six
are defined over L, and their coordinates recover both radicals;
L is the full six-division field, of degree four. The good primes 37 and 43 split completely
in L; both residue curves have 36 points. Assume prime-to-p torsion injects under good
reduction at the corresponding degree-one places. The torsion groups over ℚ, ℚ(√−7),
ℚ(√−3), ℚ(√21), L are respectively C₆, C₂×C₆, C₃×C₆, C₆, C₆×C₆.

Source: I. Connell, *Elliptic Curve Handbook*, February 1999,
[§2.10.2, Corollary 2.10.5 and Examples 1–2, pp. 279–280](https://www.math.rug.nl/~top/ian.pdf#page=151).
The computation over all five fields and the six-division-field identification are derived here. -/
public theorem rational_torsion_over_the_five_subfields_of_a_six_division_field :
    basisData ∧ s^2= -3 ∧ t^2= -7 ∧ adjoin ℚ ({s,t}:Set L)=⊤ ∧ Module.finrank ℚ L=4 ∧
    (∀ x y : L,(W L).Equation x y ↔ (2*y+x+1)^2=(x-1)*(4*x^2+5*x+23)) ∧
    (W ℚ).Ψ₃=(X-2)*(3*X+1)*(X^2+2*X+13) ∧
    Nat.card (W (ZMod 37)).Point=36 ∧ Nat.card (W (ZMod 43)).Point=36 ∧
    (∀ p : ℕ,p=37 ∨ p=43 → ∃ a b : ZMod p,a^2= -3 ∧ b^2= -7) ∧
    (let f := Point.map (W':=W ℤ) (algebraMap L (AlgebraicClosure L)).toIntAlgHom
     ∀ z : ((W ℤ)⁄(AlgebraicClosure L)).Point,(6:ℕ) • z=0 → ∃ x : ((W ℤ)⁄L).Point, f x=z) ∧
    (∀ F : IntermediateField ℚ L,
      ((∀ z : (W L).Point,(2:ℕ) • z=0 → ∀ x y,affineCoords z=some (x,y) → x∈F ∧ y∈F) ↔ t∈F) ∧
      ((∀ z : (W L).Point,(3:ℕ) • z=0 → ∀ x y,affineCoords z=some (x,y) → x∈F ∧ y∈F) ↔ s∈F)) ∧
    (Reduction → ∀ k : Fin 5,
      Nonempty (AddCommGroup.torsion (W (field k)).Point ≃+ ZMod 6 × ZMod (extra k))) := by
  refine ⟨basisCheck,by decide +kernel,by decide +kernel,allSpace,dim,?_,?_,n37,n43,?_,?_,
    minFields,fun red k => group red k⟩
  · intro x y; rw [equation_iff]; simp only [W,one_mul,zero_mul,add_zero]; constructor <;> intro e
    · linear_combination 4*e
    · linear_combination e/4
  · simp [W,Ψ₃,b₂,b₄,b₆,b₈,Polynomial.C_ofNat]; ring
  · intro p h; rcases h with rfl|rfl <;> decide +kernel
  · dsimp only; intro z h; obtain ⟨i,e⟩ := geom z h; exact ⟨_,e⟩
end MetaMathlibExt
