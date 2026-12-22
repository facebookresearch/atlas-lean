/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GaussianOrder
public local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev O := ℤ_[7]
private abbrev K := ℚ_[7]
/-- Gaussian coordinates over a commutative ring, with i²=−1. -/
public abbrev Gaussian (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0
private abbrev B := O × Gaussian O
private abbrev E := K × Gaussian K
private def coeff {R : Type*} [CommRing R] (a b c : R) : R × Gaussian R := (a,⟨b,c⟩)
private def v {R : Type*} [CommRing R] (a b c : R) := coeff a (a-49*c) (7*b)
private lemma prodV {R : Type*} [CommRing R] (a b c x y z : R) : v a b c*v x y z=
    v (a*x) (a*y+b*x-49*(b*z+c*y)) (a*z+b*y+c*x-49*c*z) := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply QuadraticAlgebra.ext <;> simp [v,coeff] <;> ring
/-- The order of pairs (a,b+ci) with 49 dividing b−a and 7 dividing c. -/
public noncomputable def order : Subalgebra ℤ_[7] (ℤ_[7] × Gaussian ℤ_[7]) where
  carrier := {w | ∃ a b c,w=v a b c}
  add_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨x,y,z,rfl⟩; refine ⟨a+x,b+y,c+z,?_⟩
    refine Prod.ext ?_ ?_
    · rfl
    · apply QuadraticAlgebra.ext <;> dsimp [v,coeff] <;> ring
  mul_mem' := by rintro _ _ ⟨a,b,c,rfl⟩ ⟨x,y,z,rfl⟩; exact ⟨_,_,_,prodV ..⟩
  algebraMap_mem' r := ⟨r,0,0,by
    refine Prod.ext ?_ ?_
    · rfl
    · apply QuadraticAlgebra.ext <;> dsimp [v,coeff] <;> ring⟩
private lemma mem (x : B) : x∈order ↔ 49∣x.2.re-x.1 ∧ 7∣x.2.im := by
  constructor
  · rintro ⟨a,b,c,rfl⟩; exact ⟨⟨-c,by dsimp [v,coeff]; ring⟩,⟨b,rfl⟩⟩
  · rintro ⟨⟨c,hc⟩,⟨b,hb⟩⟩; refine ⟨x.1,b,-c,?_⟩
    refine Prod.ext (by rfl) ?_; apply QuadraticAlgebra.ext
    · change x.2.re=x.1-49*(-c); linear_combination hc
    · exact hb
private noncomputable def T : B := coeff 0 0 7
private lemma monogenic : Algebra.adjoin O {T}=order ∧ T*(T^2+49)=0 := by
  have T0 : v (0:O) 1 0=T := by
    refine Prod.ext (by rfl) ?_; apply QuadraticAlgebra.ext <;> dsimp [v,T,coeff] <;> ring
  have T2 : T^2=coeff 0 (-49) 0 := by
    rw [sq]; apply Prod.ext <;> try apply QuadraticAlgebra.ext
    all_goals dsimp [T,coeff]; ring
  let A := Algebra.adjoin O {T}; have h : T∈A := Algebra.subset_adjoin (by simp)
  constructor
  · apply le_antisymm
    · apply Algebra.adjoin_le; rintro _ ⟨⟩; exact ⟨0,1,0,T0.symm⟩
    · rintro _ ⟨a,b,c,rfl⟩
      have eq : v a b c=algebraMap O B a+b • T+c • T^2 := by
        rw [T2]; apply Prod.ext <;> try apply QuadraticAlgebra.ext
        all_goals dsimp [v,T,coeff,pow_two]; ring
      exact eq ▸ A.add_mem (A.add_mem (A.algebraMap_mem a) (A.smul_mem h b))
        (A.smul_mem (A.pow_mem h 2) c)
  · rw [T2]; have h : (49:B)=coeff 49 49 0 := by rfl
    rw [h]; apply Prod.ext <;> try apply QuadraticAlgebra.ext
    all_goals dsimp [T,coeff]; ring
private noncomputable def defect : B →+ ZMod 49 × ZMod 7 where
  toFun x := (PadicInt.toZModPow 2 (x.2.re-x.1),PadicInt.toZMod x.2.im)
  map_zero' := by simp
  map_add' x y := by apply Prod.ext <;> simp; abel
private lemma quotient : Nonempty ((B ⧸ order.toSubring.toAddSubgroup) ≃+ ZMod 49 × ZMod 7) := by
  have dz (u : O) (n : ℕ) : PadicInt.toZModPow n u=0 ↔ (7:O)^n∣u := by
    change u∈RingHom.ker _ ↔ _; rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]; norm_num
  have one (u : O) : PadicInt.toZMod u=0 ↔ (7:O)∣u := by
    change u∈RingHom.ker _ ↔ _
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    norm_num
  have eq : order.toSubring.toAddSubgroup=defect.ker := by
    ext x; change x∈order ↔ (PadicInt.toZModPow 2 (x.2.re-x.1),PadicInt.toZMod x.2.im)=0
    rw [mem,Prod.mk_eq_zero,dz,one]; norm_num
  have sur : Function.Surjective defect := fun ⟨a,b⟩ => ⟨coeff 0 (a.val:O) (b.val:O),by
    change (PadicInt.toZModPow 2 ((a.val:O)-0),PadicInt.toZMod (b.val:O))=(a,b)
    rw [sub_zero,map_natCast,map_natCast]; exact Prod.ext a.natCast_zmod_val b.natCast_zmod_val⟩
  rw [eq]; exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective defect sur⟩
private lemma conductor (x : B) : (∀ y : B,x*y∈order) ↔ ∃ z : B,x=(49:O) • z := by
  obtain ⟨a,b,c⟩ := x
  constructor
  · intro h
    obtain ⟨u,hu⟩ := ((mem _).mp (h (coeff 1 0 0))).1
    obtain ⟨v,hv⟩ := ((mem _).mp (h (coeff 0 1 0))).1
    obtain ⟨w,hw⟩ := ((mem _).mp (h (coeff 0 0 1))).1
    refine ⟨coeff (-u) v (-w),?_⟩; apply Prod.ext
    · dsimp [coeff] at hu ⊢; linear_combination -hu
    · apply QuadraticAlgebra.ext
      · change b*1+(-1)*c*0-a*0=49*v at hv; change b=49*v; linear_combination hv
      · dsimp [coeff] at hw ⊢; linear_combination -hw
  · rintro ⟨z,h⟩ y; rw [h,smul_mul_assoc,mem]
    exact ⟨⟨(z*y).2.re-(z*y).1,by dsimp; ring⟩,
      ⟨7*(z*y).2.im,by dsimp; ring⟩⟩

/-- The embedding of integral Gaussian pairs into the rational product algebra. -/
public noncomputable def embed : (ℤ_[7] × Gaussian ℤ_[7]) →ₐ[ℤ_[7]] (ℚ_[7] × Gaussian ℚ_[7]) where
  toFun x := coeff (x.1:K) (x.2.re:K) (x.2.im:K)
  map_zero' := by apply Prod.ext <;> (try apply QuadraticAlgebra.ext) <;> rfl
  map_one' := by apply Prod.ext <;> (try apply QuadraticAlgebra.ext) <;> rfl
  map_add' _ _ := by apply Prod.ext <;> (try apply QuadraticAlgebra.ext) <;> rfl
  map_mul' x y := by
    apply Prod.ext <;> try apply QuadraticAlgebra.ext
    all_goals dsimp [coeff]
  commutes' _ := by apply Prod.ext <;> (try apply QuadraticAlgebra.ext) <;> rfl
private lemma embedV (a b c : O) : embed (v a b c)=v (a:K) (b:K) (c:K) := by
  change coeff (a:K) ((a-49*c:O):K) ((7*b:O):K)=_
  exact Prod.ext (by rfl) (QuadraticAlgebra.ext (by rfl) (by rfl))
public noncomputable instance orderAlgebra : Algebra order (ℚ_[7] × Gaussian ℚ_[7]) :=
  (embed.comp order.val).toRingHom.toAlgebra
private instance embedTower : IsScalarTower O order E := IsScalarTower.of_algebraMap_eq fun r =>
  (embed.commutes r).symm
private lemma integral (x : E) : IsIntegral order x ↔ ∃ z : B,embed z=x := by
  let incl := algebraMap O K
  have two : IsUnit (2:O) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 7 2))
  obtain ⟨half,hh⟩ := isUnit_iff_dvd_one.mp two
  have half' : (1:K)=2*(half:K) := by exact congrArg (fun z : O => (z:K)) hh
  have div2 (u : K) (h : 2*u∈Set.range incl) : u∈Set.range incl := by
    obtain ⟨a,ha⟩ := h; use half*a; change ((half*a:O):K)=u; rw [PadicInt.coe_mul]
    change (a:K)=2*u at ha; rw [ha]; linear_combination -u*half'
  have gi : IsIntegral O (QuadraticAlgebra.omega : Gaussian K) :=
    QuadraticAlgebra.isIntegral_omega ⟨-1,by simp⟩ ⟨0,map_zero _⟩
  constructor
  · intro h; have h' := isIntegral_trans (R:=O) x h
    obtain ⟨ha,hb⟩ := IsIntegral.pair_iff.mp h'
    obtain ⟨a,ea⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp ha
    have tb := QuadraticAlgebra.trace_mem_range_of_isIntegral hb
    have tc := QuadraticAlgebra.trace_mem_range_of_isIntegral ((gi.neg).mul hb)
    obtain ⟨b,eb⟩ := div2 x.2.re (by simpa [incl,QuadraticAlgebra.trace_def] using tb)
    obtain ⟨c,ec⟩ := div2 x.2.im (by simpa [incl,QuadraticAlgebra.trace_def] using tc)
    exact ⟨coeff a b c,Prod.ext ea (QuadraticAlgebra.ext eb ec)⟩
  · rintro ⟨z,rfl⟩; exact (IsIntegral.map embed (IsIntegral.of_finite O z)).tower_top
private lemma trE (a b c : K) : Algebra.trace K E (coeff a b c)=a+2*b := by
  rw [Algebra.trace_prod_apply,Algebra.trace_self_apply]
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (-1:K) 0),Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,
    QuadraticAlgebra.basis_repr_apply,coeff]; ring
private lemma pairTrace (x : E) (a b c : O) : Algebra.trace K E (x*embed (v a b c))=
    (x.1+2*x.2.re)*(a:K)+(-14*x.2.im)*(b:K)+(-98*x.2.re)*(c:K) := by
  have e : x*embed (v a b c)=coeff (x.1*a) (x.2.re*((a:K)-49*c)-x.2.im*(7*b))
      (x.2.re*(7*b)+x.2.im*((a:K)-49*c)) := by
    rw [embedV]; apply Prod.ext <;> (try apply QuadraticAlgebra.ext) <;> dsimp [v,coeff] <;> ring
  rw [e,trE]; ring
private noncomputable def scale : E := coeff 49 (-98) 0
private lemma dual (x : E) : (∀ z∈order,Algebra.trace K E (x*embed z)∈Set.range (algebraMap O K)) ↔
    ∃ z∈order,embed z=scale*x := by
  constructor
  · intro h
    have test (a b c : O) := h (v a b c) (show v a b c∈order from ⟨a,b,c,rfl⟩)
    obtain ⟨u,hu⟩ := test 1 0 0; obtain ⟨y,hy⟩ := test 0 1 0; obtain ⟨t,ht⟩ := test 0 0 1
    simp only [pairTrace,PadicInt.coe_one,PadicInt.coe_zero,mul_one,mul_zero,
      add_zero,zero_add] at hu hy ht
    refine ⟨v (49*u+t) y u,⟨_,_,_,rfl⟩,?_⟩
    change (u:K)=_ at hu; change (y:K)=_ at hy; change (t:K)=_ at ht
    rw [embedV]
    apply Prod.ext <;> try apply QuadraticAlgebra.ext
    · change (49:K)*u+t=49*x.1
      rw [hu,ht]; ring
    · change (49:K)*u+t-49*u= -98*x.2.re+(-1)*0*x.2.im
      rw [hu,ht]; ring
    · change (7:K)*y= -98*x.2.im+0*x.2.re+0*0*x.2.im
      rw [hy]; ring
  · rintro ⟨_,⟨a,b,c,rfl⟩,e⟩ _ ⟨u,y,t,rfl⟩; rw [pairTrace]
    have ea := congrArg Prod.fst e
    have eb := congrArg (fun q : E => q.2.re) e; have ec := congrArg (fun q : E => q.2.im) e
    rw [embedV] at ea eb ec; dsimp [scale,coeff,v] at ea eb ec
    refine ⟨c*u+b*y+(a-49*c)*t,?_⟩; change (c:K)*u+(b:K)*y+((a:K)-49*c)*t=_
    linear_combination (u:K)/49*ea-(u:K)/49*eb+(y:K)/7*ec+(t:K)*eb


/-- Projection of a Gaussian pair onto its rational coordinate. -/
public noncomputable def augmentation : order →ₐ[ℤ_[7]] ℤ_[7] :=
  (AlgHom.fst _ _ _).comp order.val
private noncomputable abbrev J := RingHom.ker augmentation.toRingHom
private noncomputable def mk (a b c : O) : order := ⟨v a b c,a,b,c,rfl⟩
private lemma repr (x : order) : ∃ a b c : O,x=mk a b c := by
  obtain ⟨a,b,c,h⟩ := x.prop; exact ⟨a,b,c,Subtype.ext h⟩
private lemma coeffs (a b c e f g : O) : mk a b c=mk e f g ↔ a=e ∧ b=f ∧ c=g := by
  constructor
  · intro h; have ha := congrArg (fun z : order => z.val.1) h
    change a=e at ha; subst e
    have hb := congrArg (fun z : order => z.val.2.im) h
    have hc := congrArg (fun z : order => z.val.2.re) h
    change 7*b=7*f at hb; change a-49*c=a-49*g at hc
    exact ⟨rfl,mul_left_cancel₀ (by norm_num : (7:O)≠0) hb,
      mul_left_cancel₀ (by norm_num : (49:O)≠0) (sub_right_injective hc)⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
private lemma uniqueCoords (z : B) : z∈order ↔ ∃! p : O × O × O,z=v p.1 p.2.1 p.2.2 := by
  constructor
  · rintro ⟨a,b,c,rfl⟩; refine ⟨(a,b,c),rfl,?_⟩
    rintro ⟨u,f,g⟩ h
    have he : mk a b c=mk u f g := Subtype.ext h
    obtain ⟨rfl,rfl,rfl⟩ := (coeffs ..).mp he; rfl
  · rintro ⟨⟨a,b,c⟩,h,_⟩; exact ⟨a,b,c,h⟩
private noncomputable abbrev t := mk 0 1 0
private lemma action (a b c : O) : t*mk a b c=mk 0 (a-49*c) b := by
  apply Subtype.ext; change v (0:O) 1 0*v a b c=_; rw [prodV]; simp [mk]
private lemma action2 (a b c : O) : t^2*mk a b c=mk 0 (-49*b) (a-49*c) := by
  rw [sq,mul_assoc,action,action]; simp
private lemma principal : J=Ideal.span {t} := by
  apply le_antisymm
  · intro z hz; obtain ⟨a,b,c,rfl⟩ := repr z; change a=0 at hz; subst a
    rw [Ideal.mem_span_singleton]; exact ⟨mk b c 0,by rw [action]; simp⟩
  · apply Ideal.span_le.mpr; rintro _ ⟨⟩; rfl
private lemma sqJ (b c : O) : mk 0 b c∈J^2 ↔ 49∣b := by
  rw [principal,Ideal.span_singleton_pow,Ideal.mem_span_singleton]; constructor
  · rintro ⟨z,h⟩; obtain ⟨a,f,g,rfl⟩ := repr z; rw [action2,coeffs] at h
    exact ⟨-f,by rw [h.2.1]; ring⟩
  · rintro ⟨f,rfl⟩; refine ⟨mk c (-f) 0,?_⟩; rw [action2,coeffs]; simp
private lemma annih : Ideal.map augmentation.toRingHom J.annihilator=Ideal.span {49} := by
  have sur : Function.Surjective augmentation.toRingHom := fun a => ⟨mk a 0 0,rfl⟩
  ext a; rw [Ideal.mem_map_iff_of_surjective _ sur,Ideal.mem_span_singleton]; constructor
  · rintro ⟨z,h,rfl⟩; obtain ⟨a,b,c,rfl⟩ := repr z
    have ht := Submodule.mem_annihilator.mp h t (show t∈J from rfl)
    change mk a b c*t=0 at ht; rw [mul_comm,action] at ht
    have e : (0:order)=mk 0 0 0 := by
      apply Subtype.ext; apply Prod.ext <;> try apply QuadraticAlgebra.ext
      all_goals norm_num [mk,v,coeff]
    rw [e,coeffs] at ht; exact ⟨c,sub_eq_zero.mp ht.2.1⟩
  · rintro ⟨c,rfl⟩; refine ⟨mk (49*c) 0 c,?_,rfl⟩; apply Submodule.mem_annihilator.mpr
    intro z hz; obtain ⟨a,b,d,rfl⟩ := repr z; change a=0 at hz; subst a
    apply Subtype.ext; change v (49*c) 0 c*v 0 b d=0
    apply Prod.ext <;> try apply QuadraticAlgebra.ext
    all_goals dsimp [v,coeff]; ring
private noncomputable def coeffMap : O →ₗ[O] J where
  toFun b := ⟨mk 0 b 0,rfl⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> try apply QuadraticAlgebra.ext
    all_goals dsimp [mk,v,coeff]; ring
  map_smul' _ _ := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> try apply QuadraticAlgebra.ext
    all_goals dsimp [mk,v,coeff]; ring
/-- The scalar action of the seven-adic integers on residues modulo forty-nine. -/
public noncomputable instance residue49 : Algebra ℤ_[7] (ZMod 49) :=
  (PadicInt.toZModPow 2).toAlgebra
private noncomputable def cot : J.Cotangent ≃ₗ[O] ZMod 49 := by
  let f := (J.toCotangent.restrictScalars O).comp coeffMap
  let r := Algebra.linearMap O (ZMod 49)
  have sur : Function.Surjective f := by
    intro z; obtain ⟨x,rfl⟩ := J.toCotangent_surjective z; obtain ⟨a,b,c,h⟩ := repr x.val
    have hx := x.prop; rw [h] at hx; change a=0 at hx; subst a
    refine ⟨b,?_⟩; change J.toCotangent _=J.toCotangent x; rw [Ideal.toCotangent_eq]
    change mk 0 b 0-x.val∈J^2; rw [h]
    have eq : mk 0 b 0-mk 0 b c=mk 0 0 (-c) := by
      apply Subtype.ext; apply Prod.ext <;> try apply QuadraticAlgebra.ext
      all_goals dsimp [mk,v,coeff]; ring
    rw [eq,sqJ]; exact dvd_zero _
  have eq : LinearMap.ker f=LinearMap.ker r := by
    ext b; change J.toCotangent (coeffMap b)=0 ↔ b∈RingHom.ker (PadicInt.toZModPow 2)
    rw [Ideal.toCotangent_eq_zero,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]; change
      mk 0 b 0∈J^2 ↔ _
    rw [sqJ]; norm_num
  have sr : Function.Surjective r := fun u => ⟨u.val,by
    change PadicInt.toZModPow 2 (u.val:O)=u; rw [map_natCast,ZMod.natCast_zmod_val]⟩
  exact (f.quotKerEquivOfSurjective sur).symm.trans
    ((Submodule.quotEquivOfEq _ _ eq).trans (r.quotKerEquivOfSurjective sr))
private lemma nonsquare (x : K) : x^2≠ -1 := by
  intro h; have hh := congrArg norm h; rw [norm_pow,norm_neg,norm_one] at hh
  let y : O := ⟨x,by
    change ‖x‖≤1; by_contra! hgt
    nlinarith [mul_pos (sub_pos.mpr hgt) (show 0<‖x‖+1 by positivity)]⟩
  have e : y^2= -1 := Subtype.ext h
  have e' := congrArg (PadicInt.toZMod (p:=7)) e
  rw [map_pow,map_neg,map_one] at e'
  exact (by decide +kernel : ∀ z : ZMod 7, z^2≠ -1) _ e'
private noncomputable def family : Fin 3 → B := ![v 1 0 0,v 0 1 0,v 0 0 1]
private lemma gram :
    (Matrix.of (fun i j => Algebra.trace K E (embed (family i)*embed (family j)))).det=
    -4*(7:K)^6 := by
  let G : Matrix (Fin 3) (Fin 3) K := !![3,0,-98;0,-98,0;-98,0,4802]
  have pairV (a b c u y t : O) : Algebra.trace K E (embed (v a b c)*embed (v u y t))=
      ((a:K)+2*((a:K)-49*c))*u+(-14*(7*(b:K)))*y+(-98*((a:K)-49*c))*t := by
    rw [pairTrace,embedV]; rfl
  have eq : Matrix.of (fun i j => Algebra.trace K E (embed (family i)*embed (family j)))=G := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply] <;>
      change Algebra.trace K E (embed (v _ _ _)*embed (v _ _ _))=_ <;>
      rw [pairV] <;> norm_num [G]
  rw [eq,Matrix.det_fin_three]; norm_num [G]
end GaussianOrder
open GaussianOrder
attribute [local instance] GaussianOrder.primeSeven

/-- **The normalization and trace dual of a septadic Gaussian congruence order.**
Let O=ℤ₇, K=ℚ₇ and i²=−1. In B=O×O[i] put A={(a,b+ci) : b−a∈49O, c∈7O}.
For θ=(0,7i), the basis 1,θ,θ² gives A≅O[X]/(X(X²+49)). The normalization in K×K(i)
is B; B/A≅ℤ/49⊕ℤ/7 has order 343 and the conductor is 49B. For the augmentation
π(a,b+ci)=a, its kernel J satisfies J/J²≅ℤ/49 and π(Ann J)=49O.
The ordinary algebra trace is Tr(a,b+ci)=a+2b. The trace dual is
Aᵛ={x : Tr(xA)⊆O}=(49,−98)⁻¹A; the basis discriminant is −4·7⁶.

Source: H. Darmon, F. Diamond and R. Taylor, *Fermat’s Last Theorem*,
[§5.1, Example 6, p. 140](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=140).
The normalization, conductor and trace-dual computations are deduced for the prime seven. -/
public theorem the_normalization_and_trace_dual_of_a_septadic_gaussian_congruence_order :
    let θ : ℤ_[7] × Gaussian ℤ_[7] := (0,⟨0,7⟩)
    let e : Fin 3 → ℤ_[7] × Gaussian ℤ_[7] := ![(1,⟨1,0⟩),θ,(0,⟨-49,0⟩)]
    (∀ x : ℚ_[7], x^2≠ -1) ∧
    (∀ x, x∈order ↔ 49∣x.2.re-x.1 ∧ 7∣x.2.im) ∧
    (∀ z, z∈order ↔ ∃! p : ℤ_[7] × ℤ_[7] × ℤ_[7],
      z=(p.1,⟨p.1-49*p.2.2,7*p.2.1⟩)) ∧
    Algebra.adjoin ℤ_[7] {θ}=order ∧ θ*(θ^2+49)=0 ∧
    (∀ x : ℚ_[7] × Gaussian ℚ_[7], IsIntegral order x ↔ ∃ z,embed z=x) ∧
    Nonempty (((ℤ_[7] × Gaussian ℤ_[7]) ⧸ order.toSubring.toAddSubgroup) ≃+ ZMod 49 × ZMod 7) ∧
    Nat.card ((ℤ_[7] × Gaussian ℤ_[7]) ⧸ order.toSubring.toAddSubgroup)=343 ∧
    (∀ x, (∀ y,x*y∈order) ↔ ∃ z,x=(49:ℤ_[7]) • z) ∧
    (let J := RingHom.ker augmentation.toRingHom;
      Nonempty (J.Cotangent ≃ₗ[ℤ_[7]] ZMod 49) ∧
      Ideal.map augmentation.toRingHom J.annihilator=Ideal.span {49}) ∧
    (∀ x, (∀ z∈order,Algebra.trace ℚ_[7] _ (x*embed z)∈Set.range (algebraMap ℤ_[7] ℚ_[7])) ↔
      ∃ z∈order,embed z=((49,⟨-98,0⟩) : ℚ_[7] × Gaussian ℚ_[7])*x) ∧
    (Matrix.of (fun i j => Algebra.trace ℚ_[7] _ (embed (e i)*embed (e j)))).det=
      -4*(7:ℚ_[7])^6 := by
  dsimp only; refine ⟨nonsquare,mem,uniqueCoords,monogenic.1,monogenic.2,integral,quotient,
    (Nat.card_congr quotient.some.toEquiv).trans (by rw [Nat.card_eq_fintype_card]; decide +kernel),
    conductor,⟨⟨cot⟩,annih⟩,dual,?_⟩
  have ef : family=(![(1,⟨1,0⟩),T,(0,⟨-49,0⟩)] : Fin 3 → B) := by
    funext i; fin_cases i <;> apply Prod.ext <;> (try apply QuadraticAlgebra.ext) <;>
      dsimp [family,v,coeff,T] <;> ring_nf
    all_goals rfl
  have h := gram; rw [ef] at h; exact h

end MetaMathlibExt
