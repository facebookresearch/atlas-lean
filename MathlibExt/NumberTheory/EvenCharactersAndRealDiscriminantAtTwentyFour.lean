/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic

/-! # Even characters and the maximal real field at level twenty-four -/

namespace MetaMathlibExt
open Polynomial IntermediateField IsCyclotomicExtension NumberField Module
private abbrev d (i : Fin 4) : ℕ := ![1,8,12,24] i
private def sign (i : Fin 4) (x : ZMod 24) : ℤ :=
  let k := x.val
  let a : ℤ := if k%8=1 ∨ k%8=7 then 1 else -1
  let b : ℤ := if k%12=1 ∨ k%12=11 then 1 else -1
  if k.Coprime 24 then ![1,a,b,a*b] i else 0
private def row (i : Fin 4) : MulChar (ZMod 24) ℤ where
  toFun := sign i
  map_one' := (by decide : ∀ i, sign i 1=1) i
  map_mul' := (by decide +kernel : ∀ i (x y : ZMod 24),sign i (x*y)=sign i x*sign i y) i
  map_nonunit' := (by decide +kernel : ∀ i (x : ZMod 24),¬IsUnit x → sign i x=0) i
private noncomputable abbrev chi (i : Fin 4) : DirichletCharacter ℂ 24 :=
    (row i).ringHomComp (Int.castRingHom ℂ)
private lemma conductors (i : Fin 4) : (chi i).conductor=d i := by
  let c := (chi i).conductor; have dvd := DirichletCharacter.conductor_dvd_level (chi i)
  let j : Fin 25 := ⟨c,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩
  have iff (t : Fin 25) (T : t.val∣24) : (chi i).FactorsThrough t.val ↔ d i∣t.val := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap T]; constructor
    · intro H; apply (by decide +kernel : ∀ i (t : Fin 25) (T : t.val∣24),
          (∀ x : (ZMod 24)ˣ, ZMod.unitsMap T x=1 → sign i x=1) → d i∣t.val) i t T
      intro u U
      have E := congrArg Units.val (H U)
      change ((sign i u:ℤ):ℂ)=1 at E
      exact_mod_cast E
    · intro D u U; apply Units.ext; change ((sign i u:ℤ):ℂ)=1
      exact_mod_cast (by decide +kernel : ∀ i (t : Fin 25) (T : t.val∣24), d i∣t.val →
        ∀ x : (ZMod 24)ˣ, ZMod.unitsMap T x=1 → sign i x=1) i t T D u U
  have thru (t : Fin 25) (T : t.val∣24) : c∣t.val ↔ d i∣t.val := by
    rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd (chi i) T,
      DirichletCharacter.mem_conductorSet_iff,iff t T]
  have D := (by decide : ∀ i, d i∣24) i
  exact Nat.dvd_antisymm ((thru ⟨d i,by have := Nat.le_of_dvd (by decide : 0<24) D; omega⟩ D).mpr
      dvd_rfl) ((thru j dvd).mp dvd_rfl)
private lemma characters (χ : DirichletCharacter ℂ 24) :
    χ (-1)=1 ↔ ∃ i, χ=chi i := by
  constructor
  · intro H
    have sq (x : (ZMod 24)ˣ) : χ x=1 ∨ χ x= -1 := sq_eq_one_iff.mp (by rw [← map_pow,
        show x.val^2=1 from (by decide +kernel : ∀ u : (ZMod 24)ˣ, u.val^2=1) x,map_one])
    have G (u : (ZMod 24)ˣ) : ∃ i j k : Fin 2, u.val=(-1:ZMod 24)^i.val*5^j.val*7^k.val :=
      (by decide +kernel : ∀ u : (ZMod 24)ˣ, ∃ i j k : Fin 2,
          u.val=(-1:ZMod 24)^i.val*5^j.val*7^k.val) u
    have eqRows (m : Fin 4) (E5 : χ 5=chi m 5) (E7 : χ 7=chi m 7) : χ=chi m := by
      have Em : chi m (-1)=1 := by
        change ((sign m (-1):ℤ):ℂ)=1; exact_mod_cast (by decide : ∀ i, sign i (-1)=1) m
      apply MulChar.ext; intro u; obtain ⟨i,j,k,K⟩ := G u; rw [K]
      simp only [map_mul,map_pow,E5,E7,H,Em]
    obtain A|A := sq (ZMod.unitOfCoprime 5 (by decide)) <;>
      obtain B|B := sq (ZMod.unitOfCoprime 7 (by decide))
    all_goals change χ 5=_ at A; change χ 7=_ at B
    · refine ⟨0,eqRows _ (A.trans ?_) (B.trans ?_)⟩
      · change _=((sign 0 5:ℤ):ℂ); exact_mod_cast (by decide : 1=sign 0 5)
      · change _=((sign 0 7:ℤ):ℂ); exact_mod_cast (by decide : 1=sign 0 7)
    · refine ⟨3,eqRows _ (A.trans ?_) (B.trans ?_)⟩
      · change _=((sign 3 5:ℤ):ℂ); exact_mod_cast (by decide : 1=sign 3 5)
      · change _=((sign 3 7:ℤ):ℂ); exact_mod_cast (by decide : -1=sign 3 7)
    · refine ⟨1,eqRows _ (A.trans ?_) (B.trans ?_)⟩
      · change _=((sign 1 5:ℤ):ℂ); exact_mod_cast (by decide : -1=sign 1 5)
      · change _=((sign 1 7:ℤ):ℂ); exact_mod_cast (by decide : 1=sign 1 7)
    · refine ⟨2,eqRows _ (A.trans ?_) (B.trans ?_)⟩
      · change _=((sign 2 5:ℤ):ℂ); exact_mod_cast (by decide : -1=sign 2 5)
      · change _=((sign 2 7:ℤ):ℂ); exact_mod_cast (by decide : -1=sign 2 7)
  · rintro ⟨i,rfl⟩; change ((sign i (-1):ℤ):ℂ)=1; exact_mod_cast (by decide : ∀ i, sign i (-1)=1) i
private noncomputable abbrev P (R : Type) [CommRing R] : R[X] := X^4-4*X^2+1
private lemma realData {K : Type} [Field K] [CharZero K] [IsCyclotomicExtension {24} ℚ K]
    (z : K) (Z : IsPrimitiveRoot z 24) :
    let t := z+z⁻¹; let R := ℚ⟮t⟯; let θ : R := ⟨t,mem_adjoin_simple_self ℚ t⟩
    minpoly ℚ t=P ℚ ∧ (∀ x : R, IsIntegral ℤ x ↔ x∈Algebra.adjoin ℤ {θ}) ∧
      (t^3-3*t)^2=2 ∧ (t^2-2)^2=3 ∧ ℚ⟮t^3-3*t,t^2-2⟯=R := by
  classical
  let t := z+z⁻¹; let R := ℚ⟮t⟯; let θ : R := ⟨t,mem_adjoin_simple_self ℚ t⟩
  let _ : FiniteDimensional ℚ K := (Z.powerBasis ℚ).finite
  have nz := Z.ne_zero (by decide)
  have nK : finrank ℚ K=8 := (IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat
      (by decide : 0<24))).trans (by decide)
  have root : z^8-z^4+1=0 := by
    have w : z^12= -1 := (sq_eq_one_iff.mp (show (z^12)^2=1 from
        by rw [← pow_mul]; exact Z.pow_eq_one)).resolve_left
      (fun e ↦ (by decide : ¬24∣12) ((Z.pow_eq_one_iff_dvd 12).mp e))
    have a : z^4≠ -1 := by
      intro A; have T : z^8=1 := by rw [show 8=4*2 by decide,pow_mul,A]; norm_num
      exact (by decide : ¬24∣8) ((Z.pow_eq_one_iff_dvd 8).mp T)
    apply (mul_eq_zero.mp (show (z^8-z^4+1)*(z^4+1)=0 from by linear_combination w)).resolve_right
    exact fun h ↦ a (eq_neg_of_add_eq_zero_left h)
  have B : t^4-4*t^2+1=0 := by dsimp only [t]; field_simp; linear_combination root
  have mon : (P ℚ).Monic := by dsimp [P]; monicity!
  have hb : aeval t (P ℚ)=0 := by
    simpa only [P,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X] using B
  have rn : finrank ℚ R≤4 := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (natDegree_le_of_dvd (minpoly.dvd _ _ hb) mon.ne_zero).trans
        (by dsimp only [P]; compute_degree)
  have rtop : IntermediateField.adjoin R {z}=⊤ := by
    apply top_unique; have H := adjoin_primitive_root_eq_top (A:=ℚ) Z
    have Y : Algebra.adjoin ℚ {z} ≤
        ((IntermediateField.adjoin R {z}).restrictScalars ℚ).toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self (R:Type) z))
    rw [H] at Y; exact fun x _ ↦ Y (show x∈(⊤:Subalgebra ℚ K) by trivial)
  have rel : z^2=t*z-1 := by dsimp only [t]; field_simp; ring
  have rdim : finrank R K≤2 := by
    rw [← finrank_top',← rtop,adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    apply (natDegree_le_of_dvd (minpoly.dvd (R:Type) z (p:=X^2-C θ*X+1) ?_)
        (show (X^2-C θ*X+1:R[X])≠0 from
        (show (X^2-C θ*X+1:R[X]).Monic by monicity!).ne_zero)).trans (by compute_degree)
    simp only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C]
    change z^2-t*z+1=0
    linear_combination rel
  have dims := Module.finrank_mul_finrank ℚ R K; rw [nK] at dims
  have four : finrank ℚ R=4 := by interval_cases h : finrank R K <;> omega
  have two : finrank R K=2 := by rw [four] at dims; omega
  have notin : z∉R := by
    intro H
    have T : IntermediateField.adjoin R {z}=⊥ := eq_bot_iff.mpr (adjoin_simple_le_iff.mpr ⟨⟨_,H⟩,
        rfl⟩)
    have bot : (⊥ : IntermediateField R K)=⊤ := T.symm.trans rtop
    have fixed : (Set.univ : Set K) ⊆ Set.range (algebraMap R K) := by
      intro y _; exact (show y∈(⊥ : IntermediateField R K) by rw [bot]; trivial)
    have eqR : R=⊤ := top_unique fun y _ ↦ by obtain ⟨c,rfl⟩ := fixed (Set.mem_univ y); exact c.prop
    rw [eqR,finrank_top',nK] at four; omega
  have monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=ℚ) t)
  have mp : minpoly ℚ t=P ℚ := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le monic mon (minpoly.dvd _ _ hb)
    rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral _),four]
    dsimp [P]
    compute_degree
  have repr (w : K) (W : w∈Algebra.adjoin ℤ {z}) : ∃ a b : Algebra.adjoin ℤ {θ},
      w=(a.val:R)+(b.val:R)*z := by
    induction W using Algebra.adjoin_induction with
    | mem y Y => obtain rfl := Set.mem_singleton_iff.mp Y; exact ⟨0,1,by simp⟩
    | algebraMap n => exact ⟨n,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a+c,b+d,by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx; obtain ⟨c,d,rfl⟩ := hy
      let t' : Algebra.adjoin ℤ {θ} := ⟨θ,Algebra.self_mem_adjoin_singleton ℤ θ⟩
      refine ⟨a*c-b*d,a*d+b*c+b*d*t',?_⟩
      push_cast
      change _=_+(_+_*t)*z
      linear_combination (b.val:K)*(d.val:K)*rel
  refine ⟨mp,?_,?_,?_,?_⟩
  · intro x; constructor
    · intro X
      have XK := X.map (IsScalarTower.toAlgHom ℤ R K)
      obtain ⟨w,W⟩ := (Rat.isIntegralClosure_adjoin_singleton Z).isIntegral_iff.mp XK
      obtain ⟨a,b,Y⟩ := repr _ w.prop; change (w:K)=(x:K) at W; rw [W] at Y
      have zero : b=0 := by
        by_contra h; apply notin; have nb : (b.val:K)≠0 := by exact_mod_cast h
        have eq : z=((x-a.val)/b.val:R) := by push_cast; field_simp; linear_combination -Y
        exact eq ▸ ((x-a.val)/b.val:R).prop
      rw [zero] at Y; have eq : x=a.val := Subtype.ext (by simpa using Y); exact eq ▸ a.prop
    · intro X
      apply (Algebra.adjoin_le (S:=integralClosure ℤ R) (Set.singleton_subset_iff.mpr ?_)) X
      apply (isIntegral_algebraMap_iff (R:=ℤ) (B:=K)).mp
      exact (Z.isIntegral (by decide)).add (Z.inv.isIntegral (by decide))
  · linear_combination (t^2-2)*B
  · linear_combination B
  · apply le_antisymm
    · change ℚ⟮t^3-3*t,t^2-2⟯≤R
      apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.insert_subset_iff,Set.singleton_subset_iff]
      have T : t∈R := mem_adjoin_simple_self ℚ t
      exact ⟨R.sub_mem (R.toSubalgebra.pow_mem T 3) (R.mul_mem (R.natCast_mem 3) T),
          R.sub_mem (R.toSubalgebra.pow_mem T 2) (R.natCast_mem 2)⟩
    · change ℚ⟮t⟯≤ℚ⟮t^3-3*t,t^2-2⟯; apply adjoin_simple_le_iff.mpr; let J := ℚ⟮t^3-3*t,t^2-2⟯
      have v : t^3-3*t∈J := subset_adjoin ℚ _ (Set.mem_insert ..)
      have w : t^2-2∈J := subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have n : t^3-3*t≠0 := fun e ↦ by
        have W : (t^3-3*t)^2=2 := by linear_combination (t^2-2)*B
        rw [e,zero_pow (by decide)] at W; norm_num at W
      have eq : t=((t^2-2)+1)/(t^3-3*t) := (eq_div_iff n).mpr (by linear_combination B)
      change t∈J; exact eq.symm ▸ J.div_mem (J.add_mem w J.one_mem) v

private lemma disc4 {S : Type} [CommRing S] (b : Basis (Fin 4) ℤ S) (x : S)
    (B : ∀ i, b i = x ^ i.val) (X0 : x ^ 4 - 4 * x ^ 2 + 1 = 0) : Algebra.discr ℤ b=2304 := by
  let m : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,0,-1;1,0,0,0;0,1,0,4;0,0,1,0]
  have T (j : Fin 4) : x*b j=∑ i, m i j • b i := by
    simp_rw [B]
    rw [Fin.sum_univ_four]
    fin_cases j <;> norm_num [m,Matrix.cons_val_succ,
        Matrix.cons_val_zero] <;> first | (ring; done) | linear_combination X0
  have M : Algebra.leftMulMatrix b x=m := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,T]; exact congrFun (b.repr_sum_self _) i
  have V : Algebra.traceMatrix ℤ b=Matrix.of (fun i j : Fin 4 ↦ (m^(i.val+j.val)).trace) := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,B,B,← pow_add,
        Algebra.trace_eq_matrix_trace b,map_pow,M]
    rfl
  rw [Algebra.discr_def,V]; decide +kernel
private lemma integralBasis {K : Type} [Field K] [NumberField K] (x : K) (H : minpoly ℚ x = P ℚ)
    (X0 : ∀ a : K, IsIntegral ℤ a ↔ a∈Algebra.adjoin ℤ {x}) :
    ∃ b : Basis (Fin 4) ℤ (𝓞 K), (∀ i, (b i:K)=x^i.val) ∧ NumberField.discr K=2304 := by
  let S := Algebra.adjoin ℤ {x}; have ix := (X0 x).mpr (Algebra.self_mem_adjoin_singleton ℤ x)
  let pb := Algebra.adjoin.powerBasis' ix
  let e : S ≃ₐ[ℤ] 𝓞 K := Subalgebra.equivOfEq S (integralClosure ℤ K) (by ext; exact (X0 _).symm)
  have dim : pb.dim=4 := by
    have m := congrArg natDegree (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ix)
    rw [H,(minpoly.monic ix).natDegree_map] at m
    rw [Algebra.adjoin.powerBasis'_dim,← m]
    dsimp [P]
    compute_degree!
  let b := (pb.basis.map e.toLinearEquiv).reindex (finCongr dim)
  have B (i : Fin 4) : (b i:K)=x^i.val := by
    rw [show b i=_ from Basis.reindex_apply ..,Basis.map_apply,pb.basis_eq_pow]
    change ((e (pb.gen^i.val):𝓞 K):K)=_
    rw [map_pow]
    change (e pb.gen:K)^i.val=_
    congr 1
    change (pb.gen:K)=x
    rw [Algebra.adjoin.powerBasis'_gen]
  let xx : 𝓞 K := ⟨x,ix⟩
  have X : xx^4-4*xx^2+1=0 := by
    apply RingOfIntegers.ext; change x^4-4*x^2+1=0
    have a := minpoly.aeval ℚ x; rw [H] at a; simpa [P,map_ofNat] using a
  refine ⟨b,B,?_⟩
  rw [← NumberField.discr_eq_discr K b]
  exact disc4 b xx (fun i ↦ RingOfIntegers.ext (B i)) X

private lemma quadraticAction {K : Type} [Field K] [CharZero K] (z : K) (Z : IsPrimitiveRoot z 24)
    (σ : K ≃ₐ[ℚ] K) (a : (ZMod 24)ˣ) (A : σ z = z ^ a.val.val) :
    let t := z+z⁻¹; let x := t^3-3*t; let y := t^2-2
    (σ x=x ↔ chi 1 a=1) ∧ (σ y=y ↔ chi 2 a=1) ∧ (σ (x*y)=x*y ↔ chi 3 a=1) := by
  have nz := Z.ne_zero (by decide)
  have neg : z^12= -1 := (sq_eq_one_iff.mp (show (z^12)^2=1 from
      by rw [← pow_mul]; exact Z.pow_eq_one)).resolve_left
    (fun e ↦ (by decide : ¬24∣12) ((Z.pow_eq_one_iff_dvd 12).mp e))
  have pw (k : ℕ) : z^k=(-1:K)^(k/12)*z^(k%12) := by
    conv_lhs => rw [← Nat.div_add_mod k 12,pow_add,pow_mul,neg]
  have inv (k : ℕ) (L : k≤24) : (z^k)⁻¹=z^(24-k) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel L,Z.pow_eq_one]
  let t := z+z⁻¹
  have x : t^3-3*t=z^3+z^21 := by rw [← inv 3 (by decide)]; dsimp only [t]; field_simp; ring
  have y : t^2-2=z^2+z^22 := by rw [← inv 2 (by decide)]; dsimp only [t]; field_simp; ring
  have q : ∀ j : Fin 24, j.val.Coprime 24 →
      (z^(j.val*3)+z^(j.val*21)=(sign 1 j:K)*(z^3+z^21)) ∧
      (z^(j.val*2)+z^(j.val*22)=(sign 2 j:K)*(z^2+z^22)) := by
    intro j H; rw [pw (j.val*3),pw (j.val*21),pw (j.val*2),pw (j.val*22),pw 21,pw 22]; fin_cases j
    · exact False.elim ((by decide : ¬Nat.Coprime 0 24) H)
    · change ((-1:K)^0*z^3)+((-1:K)^1*z^9)=((sign 1 (1:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^0*z^2)+((-1:K)^1*z^10)=((sign 2 (1:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (1:ZMod 24)=1 by decide,show sign 2 (1:ZMod 24)=1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 2 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 3 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 4 24) H)
    · change ((-1:K)^1*z^3)+((-1:K)^8*z^9)=((sign 1 (5:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^0*z^10)+((-1:K)^9*z^2)=((sign 2 (5:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (5:ZMod 24)=-1 by decide,show sign 2 (5:ZMod 24)=-1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 6 24) H)
    · change ((-1:K)^1*z^9)+((-1:K)^12*z^3)=((sign 1 (7:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^1*z^2)+((-1:K)^12*z^10)=((sign 2 (7:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (7:ZMod 24)=1 by decide,show sign 2 (7:ZMod 24)=-1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 8 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 9 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 10 24) H)
    · change ((-1:K)^2*z^9)+((-1:K)^19*z^3)=((sign 1 (11:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^1*z^10)+((-1:K)^20*z^2)=((sign 2 (11:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (11:ZMod 24)=-1 by decide,show sign 2 (11:ZMod 24)=1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 12 24) H)
    · change ((-1:K)^3*z^3)+((-1:K)^22*z^9)=((sign 1 (13:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^2*z^2)+((-1:K)^23*z^10)=((sign 2 (13:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (13:ZMod 24)=-1 by decide,show sign 2 (13:ZMod 24)=1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 14 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 15 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 16 24) H)
    · change ((-1:K)^4*z^3)+((-1:K)^29*z^9)=((sign 1 (17:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^2*z^10)+((-1:K)^31*z^2)=((sign 2 (17:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (17:ZMod 24)=1 by decide,show sign 2 (17:ZMod 24)=-1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 18 24) H)
    · change ((-1:K)^4*z^9)+((-1:K)^33*z^3)=((sign 1 (19:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^3*z^2)+((-1:K)^34*z^10)=((sign 2 (19:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (19:ZMod 24)=-1 by decide,show sign 2 (19:ZMod 24)=-1 by decide]
      constructor <;> push_cast <;> ring
    · exact False.elim ((by decide : ¬Nat.Coprime 20 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 21 24) H)
    · exact False.elim ((by decide : ¬Nat.Coprime 22 24) H)
    · change ((-1:K)^5*z^9)+((-1:K)^40*z^3)=((sign 1 (23:ZMod 24):ℤ):K)*(z^3+((-1:K)^1*z^9)) ∧
        ((-1:K)^3*z^10)+((-1:K)^42*z^2)=((sign 2 (23:ZMod 24):ℤ):K)*(z^2+((-1:K)^1*z^10))
      rw [show sign 1 (23:ZMod 24)=1 by decide,show sign 2 (23:ZMod 24)=1 by decide]
      constructor <;> push_cast <;> ring
  have Q := q a.val (ZMod.val_coe_unit_coprime a)
  have U : σ (t^3-3*t)=(sign 1 a:K)*(t^3-3*t) := by
    rw [x,map_add,map_pow,map_pow,A,← pow_mul,← pow_mul]
    exact Q.1
  have V : σ (t^2-2)=(sign 2 a:K)*(t^2-2) := by
    rw [y,map_add,map_pow,map_pow,A,← pow_mul,← pow_mul]
    exact Q.2
  have W : sign 3 a=sign 1 a*sign 2 a := (by decide +kernel : ∀ j : (ZMod 24)ˣ,
      sign 3 j=sign 1 j*sign 2 j) a
  have nonz (j : ℕ) (H : j=2 ∨ j=3) : z^j+z^(24-j)≠0 := by
    rw [← inv j (by omega)]; intro T; have E : z^(4*j)=1 := by
      have V := eq_neg_of_add_eq_zero_left T
      have V' : (z^j)^2= -1 := by
        field_simp at V
        linear_combination V
      rw [show 4*j=(j*2)*2 by omega,pow_mul,pow_mul,V']; norm_num
    have D := (Z.pow_eq_one_iff_dvd _).mp E; rcases H with rfl|rfl <;> revert D <;> decide
  have X : t^3-3*t≠0 := x ▸ nonz 3 (Or.inr rfl); have Y : t^2-2≠0 := y ▸ nonz 2 (Or.inl rfl)
  have test (i : Fin 4) (v : K) (N : v≠0) : (sign i a:K)*v=v ↔ chi i a=1 := by
    change _ ↔ ((sign i a:ℤ):ℂ)=1; rw [mul_eq_right₀ N]; norm_cast
  change (σ (t^3-3*t)=_ ↔ _) ∧ (σ (t^2-2)=_ ↔ _) ∧ (σ ((t^3-3*t)*(t^2-2))=_ ↔ _)
  rw [map_mul,U,V,test 1 _ X,test 2 _ Y,
      show _*(_*(t^2-2))=(sign 3 a:K)*((t^3-3*t)*(t^2-2)) by rw [W,Int.cast_mul]; ring,
      test 3 _ (mul_ne_zero X Y)]
  simp

/-- **The four even characters modulo twenty-four account for the real field discriminant.**
Let $K$ be a 24th cyclotomic field over $\mathbb Q$, $ζ$ a primitive 24th root of unity in $K$, and
$t=ζ+ζ^{-1}$. The even Dirichlet characters modulo 24 are exactly four distinct characters, of
conductors 1, 8, 12 and 24. The minimal polynomial of $t$ over $\mathbb Q$ is $X^4-4X^2+1$. The
elements $t^3-3t$ and $t^2-2$ square to 2 and 3, and together they generate $\mathbb Q(t)$. The
powers $1,t,t^2,t^3$ form an integral basis of $\mathbb Q(t)$, whose discriminant is
$2304=1\cdot8\cdot12\cdot24$, the product of the four conductors. If an automorphism $σ$ of $K$
sends $ζ$ to $ζ^a$ for a unit $a$ modulo 24, then $σ$ fixes $t^3-3t$, $t^2-2$ or their product
exactly when the character of conductor 8, 12 or 24, respectively, takes the value 1 at $a$.

Source: K. Conrad, [*History of class field theory*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/cfthistory.pdf),
Theorem 5.8 and Example 5.9, p. 13, for the conductor–discriminant formula and its
quadratic case. The level-24 character and integral-basis calculations are derived here. -/
public theorem the_four_even_characters_at_twenty_four_account_for_the_real_cyclotomic_discriminant
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {24} ℚ K]
    (z : K) (Z : IsPrimitiveRoot z 24) :
    let t := z + z⁻¹; let R := ℚ⟮t⟯; let θ : R := ⟨t, mem_adjoin_simple_self ℚ t⟩
    ∃ c : Fin 4 → DirichletCharacter ℂ 24, Function.Injective c ∧
      (∀ χ, χ (-1) = 1 ↔ ∃ i, χ = c i) ∧ (∀ i, (c i).conductor = ![1, 8, 12, 24] i) ∧
      (t ^ 3 - 3 * t) ^ 2 = 2 ∧ (t ^ 2 - 2) ^ 2 = 3 ∧ ℚ⟮t ^ 3 - 3 * t, t ^ 2 - 2⟯ = R ∧
      minpoly ℚ t = X ^ 4 - 4 * X ^ 2 + 1 ∧
      (∃ b : Basis (Fin 4) ℤ (𝓞 R), ∀ i, (b i : R) = θ ^ i.val) ∧
      NumberField.discr R = 2304 ∧ NumberField.discr R = (∏ i, ((c i).conductor : ℤ)) ∧
      ∀ (σ : K ≃ₐ[ℚ] K) (a : (ZMod 24)ˣ), σ z = z ^ a.val.val →
        let x := t ^ 3 - 3 * t; let y := t ^ 2 - 2
        (σ x = x ↔ c 1 a = 1) ∧ (σ y = y ↔ c 2 a = 1) ∧ (σ (x * y) = x * y ↔ c 3 a = 1) := by
  obtain ⟨mp,I,S,T,gen⟩ := realData z Z
  let t := z+z⁻¹
  let R := ℚ⟮t⟯
  let θ : R := ⟨t,mem_adjoin_simple_self ℚ t⟩
  have M : minpoly ℚ θ=P ℚ := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ R K) (algebraMap R K).injective θ]
    exact mp
  obtain ⟨b,B,D⟩ := integralBasis θ M I
  have inj : Function.Injective chi := fun i j h ↦ (by decide : Function.Injective d)
      ((conductors i).symm.trans ((congrArg DirichletCharacter.conductor h).trans (conductors j)))
  refine ⟨chi,inj,characters,conductors,S,T,gen,mp,⟨b,B⟩,D,?_,quadraticAction z Z⟩
  change NumberField.discr R=∏ i, ((chi i).conductor:ℤ)
  rw [D]
  simp_rw [conductors]
  decide +kernel

end MetaMathlibExt
