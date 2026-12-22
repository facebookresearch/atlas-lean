/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.QuadraticAlgebra
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace MetaMathlibExt
namespace BiquadraticUnit
open NumberField
/-- The quadratic coefficient ring with integral generator satisfying g²=g−1. -/
public abbrev G := QuadraticAlgebra ℤ (-1) 1
/-- The imaginary quadratic field of discriminant minus three. -/
public abbrev F := QuadraticAlgebra ℚ (-1) 1
/-- The quartic field with second integral generator satisfying t²=t−2. -/
public abbrev K := QuadraticAlgebra F (-2) 1
/-- The integral coefficient lattice with basis one, g, t, tg. -/
public abbrev A := QuadraticAlgebra G (-2) 1
private def eG : G →+* F where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
@[simp] private lemma eGApp (x : G) : eG x=(⟨x.re,x.im⟩:F) := rfl
private def emb : A →+* K where
  toFun z := ⟨eG z.re,eG z.im⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [map_mul,map_add,show (2:G).re=2 from rfl,show (2:G).im=0 from rfl,
        show (2:F).re=2 from rfl,show (2:F).im=0 from rfl]
  map_add' x y := by apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp
@[simp] private lemma embApp (x : A) : emb x=(⟨eG x.re,eG x.im⟩:K) := rfl
@[expose] public local instance irrBase : Fact (∀ x : ℚ,x^2≠ -1+1*x) :=
  ⟨fun x h => by nlinarith [sq_nonneg (2*x-1)]⟩
@[expose] public local instance nfBase : NumberField F where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
@[expose] public local instance irrTop : Fact (∀ x : F,x^2≠ -2+1*x) := by
  constructor; intro x h; let y := 2*x-1
  have E : y^2=(-7:F) := by dsimp [y]; linear_combination 4*h
  have a := congrArg QuadraticAlgebra.re E; have b := congrArg QuadraticAlgebra.im E
  norm_num [sq,show (7:F).re=7 from rfl,show (7:F).im=0 from rfl] at a b
  have eq : y.im*(2*y.re+y.im)=0 := by linear_combination b
  rcases mul_eq_zero.mp eq with e|e
  · nlinarith [sq_nonneg y.re]
  · have r : y.im= -2*y.re := by linarith
    rw [r] at a
    exact (by decide +kernel : ¬IsSquare (21:ℕ))
      (Rat.isSquare_natCast_iff.mp ⟨3*y.re,by change (21:ℚ)=_; nlinarith⟩)
@[expose] public local instance nfTop : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.trans F K
private abbrev O := 𝓞 F
private lemma baseInts (z : F) : IsIntegral ℤ z ↔ ∃ a : G,eG a=z := by
  let r : F := ⟨-1,2⟩; have sq : r^2=((-3:ℤ):F) := by decide +kernel
  rw [←show z ∈ integralClosure ℤ F ↔ IsIntegral ℤ z from Iff.rfl,
    mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) sq
      (by rw [←Int.squarefree_natAbs]; decide +kernel) (by decide)]
  simp only [show (-3:ℤ)%4=1 by decide,ite_true,show (1+r)/2=(⟨0,1⟩:F) by decide +kernel]
  constructor
  · rintro ⟨a,b,rfl⟩; use ⟨a,b⟩; apply QuadraticAlgebra.ext <;> simp
  · rintro ⟨a,rfl⟩; use a.re,a.im; apply QuadraticAlgebra.ext <;> simp
local instance tower : @IsScalarTower ℤ O K (inferInstance : Algebra ℤ O).toSMul
    (inferInstance : Algebra O K).toSMul (inferInstance : Algebra ℤ K).toSMul :=
  IsScalarTower.of_algebraMap_eq fun n => by simp
private def base (a : G) : O := ⟨eG a,(baseInts _).mpr ⟨a,rfl⟩⟩
private def t : K := ⟨0,1⟩
private lemma intT : IsIntegral O t := QuadraticAlgebra.isIntegral_omega (R:=O)
  ⟨base (-2),rfl⟩ ⟨1,map_one _⟩
private lemma intE (x : A) : IsIntegral ℤ (emb x) := by
  have H (v : G) : IsIntegral O (algebraMap F K (eG v)) := isIntegral_algebraMap (x:=base v)
  have E : emb x=algebraMap F K (eG x.re)+algebraMap F K (eG x.im)*t := by ext <;> simp [t]
  rw [E]; exact isIntegral_trans (A:=O) _ ((H _).add ((H _).mul intT))
private lemma obs (z : K) (iz : IsIntegral ℤ z) : ∃ x y c : G,
    QuadraticAlgebra.trace z=eG x ∧ QuadraticAlgebra.trace (z*t)=eG y ∧
    QuadraticAlgebra.norm z=eG c := by
  have h : IsIntegral O z := iz.tower_top
  obtain ⟨u,a⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral h
  obtain ⟨v,b⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral (h.mul intT)
  obtain ⟨w,c⟩ := QuadraticAlgebra.norm_mem_range_of_isIntegral h
  obtain ⟨x,hx⟩ := (baseInts _).mp u.property; obtain ⟨y,hy⟩ := (baseInts _).mp v.property
  obtain ⟨z,hz⟩ := (baseInts _).mp w.property
  exact ⟨x,y,z,a.symm.trans hx.symm,b.symm.trans hy.symm,c.symm.trans hz.symm⟩
private def frac (a b c d : ℤ) : K := ⟨⟨a/7,b/7⟩,⟨c/7,d/7⟩⟩
private lemma cover (z : K) (h : IsIntegral ℤ z) : ∃ a b c d,z=frac a b c d := by
  obtain ⟨x,y,_,A,B,_⟩ := obs z h
  have U := congrArg QuadraticAlgebra.re A; have V := congrArg QuadraticAlgebra.im A
  have W := congrArg QuadraticAlgebra.re B; have Y := congrArg QuadraticAlgebra.im B
  use 3*x.re+y.re,3*x.im+y.im,x.re-2*y.re,x.im-2*y.im
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    norm_num [frac,t,QuadraticAlgebra.trace_def,
      show (2:F).re=2 from rfl,show (2:F).im=0 from rfl] at U V W Y ⊢ <;>
    linarith only [U,V,W,Y]
private def chk (a b c d : ℤ) := 7∣2*a+c ∧ 7∣2*b+d ∧ 7∣a-3*c ∧ 7∣b-3*d ∧
  49∣a^2-b^2+a*c-b*d+2*(c^2-d^2) ∧
  49∣2*a*b+b^2+a*d+b*c+b*d+2*(2*c*d+d^2)
private instance chkDec (a b c d) : Decidable (chk a b c d) := by unfold chk; infer_instance
private lemma necessary (a b c d : ℤ) (h : IsIntegral ℤ (frac a b c d)) : chk a b c d := by
  obtain ⟨x,y,z,A,B,C⟩ := obs _ h
  have X := congrArg QuadraticAlgebra.re A; have Y₀ := congrArg QuadraticAlgebra.im A
  have U := congrArg QuadraticAlgebra.re B; have V := congrArg QuadraticAlgebra.im B
  have W := congrArg QuadraticAlgebra.re C; have Y := congrArg QuadraticAlgebra.im C
  norm_num [frac,t,QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def,
    show (2:F).re=2 from rfl,show (2:F).im=0 from rfl] at X Y₀ U V W Y
  refine ⟨⟨x.re,?_⟩,⟨x.im,?_⟩,⟨y.re,?_⟩,⟨y.im,?_⟩,⟨z.re,?_⟩,⟨z.im,?_⟩⟩
  all_goals apply Int.cast_injective (α:=ℚ); push_cast
  · linear_combination 7*X
  · linear_combination 7*Y₀
  · linear_combination 7*U
  · linear_combination 7*V
  · linear_combination 49*W
  · linear_combination 49*Y
private lemma residues : ∀ a b c d : Fin 7,chk a b c d →
    a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0 := by decide +kernel
private lemma full (z : K) : IsIntegral ℤ z ↔ ∃ x : A,emb x=z := by
  constructor
  · intro h; obtain ⟨a,b,c,d,rfl⟩ := cover z h
    let x : A := ⟨⟨a/7,b/7⟩,⟨c/7,d/7⟩⟩
    have E : frac a b c d-emb x=frac (a%7) (b%7) (c%7) (d%7) := by
      have e (a : ℤ) (n : ℕ) (hn : 0<n) : (a:ℚ)/n-(a/(n:ℤ):ℤ)=(a%(n:ℤ):ℤ)/(n:ℚ) := by
        have eq : (a:ℚ)=(a%(n:ℤ):ℤ)+(n:ℚ)*(a/(n:ℤ):ℤ) := by
          exact_mod_cast (Int.emod_add_mul_ediv a n).symm
        field_simp; linarith only [eq]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
      exacts [e a 7 (by decide),e b 7 (by decide),e c 7 (by decide),e d 7 (by decide)]
    have U := necessary _ _ _ _ (E ▸ (h.sub (intE x)))
    let rem (n : ℕ) (hn : n≠0) (a : ℤ) : Fin n :=
      ⟨(a%(n:ℤ)).toNat,by
        have := Int.emod_lt_of_pos a (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℤ)<n); omega⟩
    have val (n : ℕ) (hn : n≠0) (a : ℤ) : ((rem n hn a).val:ℤ)=a%(n:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn))
    have chk' := residues (rem 7 (by decide) a) (rem 7 (by decide) b)
      (rem 7 (by decide) c) (rem 7 (by decide) d)
      (by simpa only [val,Nat.cast_ofNat] using U)
    obtain ⟨u,v,w,y⟩ := chk'
    have zero (n hn a) (h : (rem n hn a).val=0) : a%(n:ℤ)=0 := by rw [←val n hn a,h]; rfl
    have h₇ (z : ℤ) (h : (rem 7 (by decide) z).val=0) : z%7=0 := zero 7 (by decide) _ h
    rw [h₇ _ u,h₇ _ v,h₇ _ w,h₇ _ y] at E
    exact ⟨x,(sub_eq_zero.mp (E.trans (by decide +kernel))).symm⟩
  · rintro ⟨x,rfl⟩; exact intE x

private noncomputable def normalize : A ≃+* 𝓞 K := RingEquiv.ofBijective
  (emb.codRestrict (integralClosure ℤ K).toSubring intE) ⟨by
    intro x y h; have e := congrArg Subtype.val h
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
    all_goals first | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.re.re) e)
                    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.re.im) e)
                    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.im.re) e)
                    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.im.im) e),by
    intro z; obtain ⟨x,hx⟩ := (full z.val).mp z.property; exact ⟨x,Subtype.ext hx⟩⟩

private abbrev V := Fin 4 → ℤ
private def liftV (v : V) : A := ⟨⟨v 0,v 1⟩,⟨v 2,v 3⟩⟩
private def coordZ : A ≃ₗ[ℤ] V where
  toFun x := ![x.re.re,x.re.im,x.im.re,x.im.im]
  invFun := liftV
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' n x := by funext i; fin_cases i <;> simp [zsmul_eq_mul]
private noncomputable def absBasis : Module.Basis (Fin 4) ℤ (𝓞 K) :=
  (Module.Basis.ofEquivFun coordZ).map normalize.toAddEquiv.toIntLinearEquiv
private def zv (i : Fin 4) : A := liftV (Pi.single i 1)
private lemma basisA (i : Fin 4) : (absBasis i).val=emb (zv i) := by
  simp only [absBasis,Module.Basis.map_apply,Module.Basis.coe_ofEquivFun]; rfl
private def trZ (z : K) := 4*z.re.re+2*z.re.im+2*z.im.re+z.im.im
private lemma traceK (z : K) : Algebra.trace ℚ K z=trZ z := by
  rw [←Algebra.trace_trace (S:=F),Algebra.trace_quadraticAlgebra_apply,
    Algebra.trace_quadraticAlgebra_apply]
  norm_num [trZ,QuadraticAlgebra.trace_def,show (2:F).re=2 from rfl,show (2:F).im=0 from rfl]; ring
private def gram : Matrix (Fin 4) (Fin 4) ℤ := !![4,2,2,1;2,-2,1,-1;2,1,-6,-3;1,-1,-3,3]
private lemma absDisc : discr K=441 := by
  rw [←discr_eq_discr K absBasis,Algebra.discr_def]
  have matrix : Algebra.traceMatrix ℤ absBasis=gram := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]; apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_trace_int,show ((absBasis i*absBasis j:𝓞 K):K)=
      (absBasis i).val*(absBasis j).val from rfl,basisA,basisA,traceK]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [matrix,Matrix.det_succ_row_zero]; norm_num [gram,Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix_apply,Fin.succAbove]
private def z : A := ⟨⟨0,1⟩,0⟩
private def w : A := ⟨0,1⟩
private def l : A := z+w-1
private def Z : Aˣ := ⟨z,1-z,by decide +kernel,by decide +kernel⟩
private def L : Aˣ := ⟨l,-l^3-5*l,by decide +kernel,by decide +kernel⟩
private lemma noIdeal (P : Ideal (𝓞 K)) (p : ℕ) (hp : p = 2 ∨ p = 3) (hn : P.absNorm = p) :
    False := by
  classical
  have hpr : p.Prime := hp.elim (fun h => h ▸ Nat.prime_two) (fun h => h ▸ Nat.prime_three)
  have ne : P.absNorm≠0 := hn ▸ hpr.ne_zero
  let fin := (Ideal.absNorm_ne_zero_iff P).mp ne
  let ft := Fintype.ofFinite (𝓞 K ⧸ P)
  have card : Fintype.card (𝓞 K ⧸ P)=p := by
    rw [←Nat.card_eq_fintype_card,←Ideal.absNorm_eq_natCard,hn]
  let f :=
    ((ZMod.ringEquivOfPrime _ hpr card).symm.toRingHom.comp (Ideal.Quotient.mk P)).comp
      normalize.toRingHom
  rcases hp with rfl|rfl
  · have eq := congrArg f (by decide +kernel : z^2=z-1)
    rw [map_pow,map_sub,map_one] at eq; exact (by decide +kernel : ∀ a : ZMod 2,a^2≠a-1) _ eq
  · have eq := congrArg f (by decide +kernel : w^2=w-2)
    rw [map_pow,map_sub,map_ofNat] at eq; exact (by decide +kernel : ∀ a : ZMod 3,a^2≠a-2) _ eq
private lemma classOne : NumberField.classNumber K=1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I h; have rank : Module.finrank ℚ K=4 := by
    rw [←Module.finrank_mul_finrank ℚ F K,QuadraticAlgebra.finrank_eq_two,
      QuadraticAlgebra.finrank_eq_two]
  have deg := InfinitePlace.card_add_two_mul_card_eq_rank K; rw [rank] at deg
  have arch : (4/Real.pi)^InfinitePlace.nrComplexPlaces K≤(4/3:ℝ)^2 := by
    have h₁ : (4/Real.pi)≤4/3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    calc _ ≤ (4/3:ℝ)^InfinitePlace.nrComplexPlaces K := by gcongr
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [rank,absDisc] at h; norm_num at h
  have absLt : (I.val.absNorm:ℝ)<4 := by
    calc _ ≤ _ := h
         _ ≤ (4/3:ℝ)^2*(24/256*21) := by gcongr; norm_num
         _ < _ := by norm_num
  have i : I.val.absNorm<4 := by exact_mod_cast absLt
  have nz := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have eq : I.val.absNorm=1 := by by_contra d; exact noIdeal I.val _ (by omega) rfl
  rw [Ideal.absNorm_eq_one_iff.mp eq]; infer_instance
private def aa (x : A) := 4*x.re.re+2*x.re.im+2*x.im.re+x.im.im
private def bb (x : A) := 2*x.re.im+x.im.im
private def cc (x : A) := 2*x.im.re+x.im.im
private def dd (x : A) := x.im.im
private def Q (x : A) := aa x^2+3*bb x^2+7*cc x^2+21*dd x^2
private def cross (x : A) := bb x*cc x-aa x*dd x
private def nm : A →* ℤ := QuadraticAlgebra.norm.comp QuadraticAlgebra.norm
private lemma nn (x : A) : 0≤nm x := by
  let a := QuadraticAlgebra.norm x; change 0≤QuadraticAlgebra.norm a
  simp [QuadraticAlgebra.norm_def]; nlinarith [sq_nonneg a.re,sq_nonneg a.im,sq_nonneg (a.re+a.im)]
private lemma prod (x : A) : Q x^2-84*(cross x)^2=256*nm x := by
  simp [Q,cross,aa,bb,cc,dd,nm,QuadraticAlgebra.norm_def,
    show (2:G).re=2 from rfl,show (2:G).im=0 from rfl]; ring
private lemma Qmul (x y : A) : 16*Q (x*y)=Q x*Q y+84*cross x*cross y := by
  simp [Q,cross,aa,bb,cc,dd,show (2:G).re=2 from rfl,show (2:G).im=0 from rfl]; ring
private lemma cmul (x y : A) : 16*cross (x*y)=Q x*cross y+cross x*Q y := by
  simp [Q,cross,aa,bb,cc,dd,show (2:G).re=2 from rfl,show (2:G).im=0 from rfl]; ring
private noncomputable def r := Real.sqrt 21
private lemma rr : r^2=21 := Real.sq_sqrt (by norm_num)
private noncomputable def ev : A →* ℝ where
  toFun x := ((Q x:ℝ)+2*(cross x:ℝ)*r)/16
  map_one' := by norm_num [show Q 1=16 by decide +kernel,show cross 1=0 by decide +kernel]
  map_mul' x y := by
    have a : (16:ℝ)*Q (x*y)=Q x*Q y+84*cross x*cross y := by exact_mod_cast Qmul x y
    have b : (16:ℝ)*cross (x*y)=Q x*cross y+cross x*Q y := by exact_mod_cast cmul x y
    linear_combination a/256+b*r/128-(cross x:ℝ)*cross y/64*rr
private lemma pair (x : Aˣ) : ev x.val*((Q x.val:ℝ)/8-ev x.val)=1 := by
  have h := x.isUnit.map nm
  have n : nm x.val=1 :=
  (Int.isUnit_iff.mp h).resolve_right (by have := nn x.val; omega)
  have e := prod x.val; rw [n,mul_one] at e
  have E : (Q x.val:ℝ)^2-84*(cross x.val:ℝ)^2=256 := by exact_mod_cast e
  change (((Q x.val:ℝ)+2*(cross x.val:ℝ)*r)/16)*(_-(((Q x.val:ℝ)+2*(cross x.val:ℝ)*r)/16))=1
  linear_combination E/256-(cross x.val:ℝ)^2/64*rr
private lemma positive (x : Aˣ) : 0<ev x.val := by
  have h := pair x; have q : 0≤Q x.val := by unfold Q; positivity
  by_contra! H
  have hq : (0:ℝ)≤Q x.val := by exact_mod_cast q
  have non : 0≤(Q x.val:ℝ)/8-ev x.val := by linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg H non]
private lemma evL : ev L.val=(5+r)/2 := by
  change ((Q l:ℝ)+2*(cross l:ℝ)*r)/16=_
  rw [show Q l=40 by decide +kernel,show cross l=4 by decide +kernel]; push_cast; ring
private lemma evZ : ev Z.val=1 := by
  change ((Q z:ℝ)+2*(cross z:ℝ)*r)/16=_
  rw [show Q z=16 by decide +kernel,show cross z=0 by decide +kernel]; norm_num
private lemma big : 1<ev L.val := by rw [evL]; linarith [show 0≤r from Real.sqrt_nonneg _]
private lemma powE (x : Aˣ) (n : ℤ) : ev (x^n).val=ev x.val^n := by
  have h := congrArg Units.val ((Units.map ev).map_zpow x n)
  exact h.trans (by simp)
private lemma unitN (x : Aˣ) : nm x.val=1 :=
  (Int.isUnit_iff.mp (x.isUnit.map nm)).resolve_right (by have := nn x.val; omega)
private def pt (a b c d : ℤ) : A := ⟨⟨a,b⟩,⟨c,d⟩⟩
private lemma box (x : A) (h : Q x < 48) : -4≤x.re.re ∧ x.re.re≤4 ∧ -3≤x.re.im ∧ x.re.im≤3 ∧
    -2≤x.im.re ∧ x.im.re≤2 ∧ -1≤x.im.im ∧ x.im.im≤1 := by
  have lm (a : ℤ) (b : ℕ) (e : a^2<(b+1:ℕ)^2) : -(b:ℤ)≤a ∧ a≤b := by
    have h' : |a|<(b:ℤ)+1 := (sq_lt_sq₀ (abs_nonneg a) (by positivity)).mp
      (by simpa [sq_abs] using e)
    exact abs_le.mp (by omega)
  have a := lm (aa x) 6 (by
    norm_num; dsimp [Q] at h; nlinarith [sq_nonneg (bb x),sq_nonneg (cc x),sq_nonneg (dd x)])
  have b := lm (bb x) 3 (by
    norm_num; dsimp [Q] at h; nlinarith [sq_nonneg (aa x),sq_nonneg (cc x),sq_nonneg (dd x)])
  have c := lm (cc x) 2 (by
    norm_num; dsimp [Q] at h; nlinarith [sq_nonneg (aa x),sq_nonneg (bb x),sq_nonneg (dd x)])
  have d := lm (dd x) 1 (by
    norm_num; dsimp [Q] at h; nlinarith [sq_nonneg (aa x),sq_nonneg (bb x),sq_nonneg (cc x)])
  dsimp [aa,bb,cc,dd] at *; omega
private lemma census : ∀ a : Fin 9,∀ b : Fin 7,∀ c : Fin 5,∀ d : Fin 3,
    let x := pt (a-4:ℤ) (b-3:ℤ) (c-2:ℤ) (d-1:ℤ)
    nm x=1 → Q x<48 → ∃ j : Fin 6,∃ k : Fin 3,x=(Z^j.val*L^((k.val:ℤ)-1)).val := by decide +kernel
private lemma generated (u : Aˣ) : ∃ j : Fin 6,∃ n : ℤ,u=Z^j.val*L^n := by
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow (positive u) big
  let y := L^(-n)*u
  have ey : ev y.val=ev L.val^(-n)*ev u.val := by
    rw [show y.val=(L^(-n)).val*u.val from rfl,map_mul,powE]
  have pos := zpow_pos (zero_lt_one.trans big) n
  have E : ev y.val=ev u.val/ev L.val^n := by rw [ey,zpow_neg,div_eq_mul_inv,mul_comm]
  have low : 1≤ev y.val := E ▸ (one_le_div pos).mpr lo
  have high : ev y.val<ev L.val := by
    rw [E]; apply (div_lt_iff₀ pos).mpr
    simpa [zpow_add_one₀ (zero_lt_one.trans big).ne',mul_comm] using hi
  have inv' : (Q y.val:ℝ)/8-ev y.val=(ev y.val)⁻¹ := by
    apply mul_left_cancel₀ (positive y).ne'; rw [pair,mul_inv_cancel₀ (positive y).ne']
  have bd : ev L.val<5 := by rw [evL]; nlinarith [rr]
  have small : Q y.val<48 := by
    have h := inv_le_one_of_one_le₀ low; exact_mod_cast (show (Q y.val:ℝ)<48 by linarith)
  obtain ⟨a,b,c,d,e,f,g,h⟩ := box y.val small
  let v := y.val
  let a₀ : Fin 9 := ⟨(v.re.re+4).toNat,by dsimp [v]; omega⟩
  let b₀ : Fin 7 := ⟨(v.re.im+3).toNat,by dsimp [v]; omega⟩
  let c₀ : Fin 5 := ⟨(v.im.re+2).toNat,by dsimp [v]; omega⟩
  let d₀ : Fin 3 := ⟨(v.im.im+1).toNat,by dsimp [v]; omega⟩
  have eq : pt (a₀-4:ℤ) (b₀-3:ℤ) (c₀-2:ℤ) (d₀-1:ℤ)=v := by
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> dsimp [pt,a₀,b₀,c₀,d₀,v] <;> omega
  obtain ⟨j,k,hk⟩ := census a₀ b₀ c₀ d₀ (eq ▸ unitN y) (eq ▸ small)
  have H : y=Z^j.val*L^((k.val:ℤ)-1) := Units.ext (eq.symm.trans hk)
  use j,(k.val:ℤ)-1+n
  calc u = L^n*y := by dsimp [y]; group
       _ = _ := by rw [H,zpow_add]; ac_rfl

private lemma repEval (j : ℕ) (n : ℤ) : ev (Z^j*L^n).val=ev L.val^n := by
  rw [Units.val_mul,map_mul,powE,Units.val_pow_eq_pow_val,map_pow,evZ,one_pow,one_mul]
private lemma unique (j k : Fin 6) (n m : ℤ) (h : Z ^ j.val * L ^ n = Z ^ k.val * L ^ m) :
    j=k ∧ n=m := by
  have e := congrArg (fun u : Aˣ => ev u.val) h
  change ev (Z^j.val*L^n).val=ev (Z^k.val*L^m).val at e
  rw [repEval,repEval] at e; obtain rfl := (zpow_right_strictMono₀ big).injective e
  exact ⟨(by decide +kernel : ∀ i l : Fin 6,Z^i.val=Z^l.val → i=l) _ _ (mul_right_cancel h),rfl⟩
private lemma orderZ : orderOf Z=6 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel); intro p hp h
  have := Nat.le_of_dvd (by decide : 0<6) h
  interval_cases p <;> first | decide +kernel | contradiction
private lemma torsion (u : Aˣ) : IsOfFinOrder u ↔ ∃ j : Fin 6,u=Z^j.val := by
  constructor
  · intro h; obtain ⟨j,n,rfl⟩ := generated u; obtain ⟨k,hk,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have val := congrArg (fun y : Aˣ => ev y.val) e
    change ev (((Z^j.val*L^n)^k).val)=ev 1 at val
    rw [Units.val_pow_eq_pow_val,map_pow,repEval,map_one] at val
    have g : ev L.val^(n*(k:ℤ))=ev L.val^(0:ℤ) := by rwa [zpow_mul,zpow_natCast,zpow_zero]
    have eq := (zpow_right_strictMono₀ big).injective g
    have zero := (mul_eq_zero.mp eq).resolve_right (by exact_mod_cast hk.ne')
    exact ⟨j,by simp [zero]⟩
  · rintro ⟨j,rfl⟩; apply IsOfFinOrder.pow
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨6,by decide,by decide +kernel⟩
private def barG : G →+* G where
  toFun x := ⟨x.re+x.im,-x.im⟩
  map_zero' := by decide +kernel
  map_one' := by decide +kernel
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp <;> ring
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp <;> ring
private def barA : A →+* A where
  toFun x := ⟨barG (x.re+x.im),-barG x.im⟩
  map_zero' := by decide +kernel
  map_one' := by decide +kernel
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp <;> ring
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp [map_mul,map_add,map_neg,map_ofNat] <;> ring
private abbrev bar := Units.map barA.toMonoidHom
private def fixed : Subgroup Aˣ := bar.eqLocus (MonoidHom.id _)
private lemma fixedE (u : Aˣ) : u∈fixed ↔ bar u=u := Iff.rfl
private noncomputable def power (u : Aˣ) : ℤ := (generated u).choose_spec.choose
private lemma logE (u : Aˣ) : ev u.val=ev L.val^(power u) := by
  have h := (generated u).choose_spec.choose_spec
  exact (congrArg (fun x : Aˣ => ev x.val) h).trans (repEval _ _)
private lemma powerE (j : Fin 6) (n : ℤ) : power (Z^j.val*L^n)=n :=
  (zpow_right_strictMono₀ big).injective ((logE _).symm.trans (repEval _ _))
private noncomputable def parity : Aˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd ((power u:ℤ):ZMod 2)
  map_one' := by
    have eq : (1:Aˣ)=Z^(0:Fin 6).val*L^(0:ℤ) := by simp
    change ((power 1:ℤ):ZMod 2)=0; rw [eq,powerE]; rfl
  map_mul' x y := by
    change ((power (x*y):ℤ):ZMod 2)=((power x:ℤ):ZMod 2)+power y
    have e : power (x*y)=power x+power y := (zpow_right_strictMono₀ big).injective (by
      rw [←logE,Units.val_mul,map_mul,logE x,logE y,zpow_add₀ (zero_lt_one.trans big).ne'])
    rw [e,Int.cast_add]
private lemma eL : power L=1 := by simpa using powerE (0:Fin 6) (1:ℤ)
private lemma eZ : power Z=0 := by simpa using powerE (1:Fin 6) (0:ℤ)
private lemma evenFixed (u : Aˣ) (fixedU : u ∈ fixed) : (2:ℤ)∣power u := by
  obtain ⟨j,n,rfl⟩ := generated u; rw [powerE]
  let k := n/2
  have F : ∀ k : ℤ,L^(2*k)∈fixed := by
    intro k; have h : L^2∈fixed := (by decide +kernel : bar (L^2)=L^2)
    simpa [zpow_mul] using fixed.zpow_mem h k
  by_contra nd
  have h : n=(2*k)+1 := by dsimp [k]; omega
  have one : Z^j.val*L ∈ fixed := by
    have e : (Z^j.val*L^n)/(L^(2*k))=Z^j.val*L := by
      rw [show n=1+2*k by omega,zpow_add,zpow_one,←mul_assoc,mul_div_cancel_right]
    exact e ▸ fixed.div_mem fixedU (F _)
  exact (by decide +kernel : ∀ q : Fin 6,bar (Z^q.val*L)≠Z^q.val*L) j one
private lemma indexTwo : (Subgroup.zpowers Z ⊔ fixed).index=2 := by
  let H := Subgroup.zpowers Z ⊔ fixed
  have ker : H=parity.ker := by
    apply le_antisymm
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr; change ((power Z:ℤ):ZMod 2)=0; rw [eZ]; rfl
      · intro u hu; change ((power u:ℤ):ZMod 2)=0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (evenFixed _ hu)
    · intro u h; change ((power u:ℤ):ZMod 2)=0 at h
      obtain ⟨j,n,rfl⟩ := generated u; rw [powerE] at h
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
      apply H.mul_mem (H.pow_mem
        ((show Subgroup.zpowers Z≤H from le_sup_left) (Subgroup.mem_zpowers Z)) _)
      apply (show fixed≤H from le_sup_right); rw [hk,zpow_mul]
      exact fixed.zpow_mem (show L^(2:ℤ)∈fixed from (by decide +kernel : bar (L^(2:ℤ))=L^(2:ℤ))) _
  have onto : Function.Surjective parity := by
    intro y; obtain ⟨n,h⟩ := ZMod.intCast_surjective y.toAdd; use Z^(0:Fin 6).val*L^n
    change Multiplicative.ofAdd ((power _:ℤ):ZMod 2)=_; rw [powerE,h]; rfl
  change H.index=2
  rw [ker,Subgroup.index_ker,parity.range_eq_top_of_surjective onto,Subgroup.card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (by simp)

end BiquadraticUnit

open BiquadraticUnit NumberField
attribute [local instance] BiquadraticUnit.irrBase BiquadraticUnit.nfBase
  BiquadraticUnit.irrTop BiquadraticUnit.nfTop

/-- **The class group and the extra CM unit in the field of minus three and minus seven.**
Use positive imaginary square roots, and put ζ=(1+√−3)/2, w=(1+√−7)/2 and λ=ζ+w−1.
The full integer ring has basis 1,ζ,w,ζw. Its discriminant is 441 and its class number is one:
the Minkowski bound is less than four, but there are no ideals of norm two or three.
Every unit has a unique expression ζʲλⁿ with 0≤j<6 and n integral. Exactly the powers of ζ
are torsion. The product of the torsion group and the units fixed by complex conjugation has
index two. The extra unit satisfies λ²=−(5+√21)/2, where √21=−√−3√−7.

Source: P. Stevenhagen, *Number Rings*, [Exercise 24, p. 64 and Exercises 30–32, p. 65](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=64).
The unit and the index-two example give explicit generators for the groups in the exercise. -/
public theorem
    the_class_group_and_the_extra_cm_unit_in_the_biquadratic_field_of_minus_three_and_minus_seven :
    let ζ : A := ⟨⟨0,1⟩,0⟩; let w : A := ⟨0,1⟩
    (∃ f : A ≃+* 𝓞 K,∀ x,(f x).val=⟨⟨x.re.re,x.re.im⟩,⟨x.im.re,x.im.im⟩⟩) ∧
    NumberField.discr K=441 ∧ NumberField.classNumber K=1 ∧
    (∀ I : Ideal (𝓞 K),Ideal.absNorm I≠2 ∧ Ideal.absNorm I≠3) ∧
    ∃ Z L : Aˣ,Z.val=ζ ∧ L.val=ζ+w-1 ∧ orderOf Z=6 ∧
      2*L.val^2= -5+(2*ζ-1)*(2*w-1) ∧ (∀ u : Aˣ,∃! p : Fin 6 × ℤ,u=Z^p.1.val*L^p.2) ∧
      (∀ u : Aˣ,IsOfFinOrder u ↔ ∃ i : Fin 6,u=Z^i.val) ∧
      ∃ σ : A →+* A,σ ζ=1-ζ ∧ σ w=1-w ∧ (∀ x,σ (σ x)=x) ∧
        (Subgroup.zpowers Z ⊔ (Units.map σ.toMonoidHom).eqLocus (MonoidHom.id _)).index=2 := by
  refine ⟨⟨normalize,fun _ => rfl⟩,absDisc,classOne,
    fun I => ⟨noIdeal I 2 (Or.inl rfl),noIdeal I 3 (Or.inr rfl)⟩,
    Z,L,rfl,rfl,orderZ,by decide +kernel,?_,torsion,barA,by decide +kernel,by decide +kernel,
    ?_,indexTwo⟩
  · intro u; obtain ⟨j,n,h⟩ := generated u; refine ⟨(j,n),h,?_⟩; rintro ⟨i,k⟩ e
    obtain ⟨a,b⟩ := unique i j k n (e.symm.trans h); exact Prod.ext a b
  · intro x; apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [barA,barG]; ring

end MetaMathlibExt
