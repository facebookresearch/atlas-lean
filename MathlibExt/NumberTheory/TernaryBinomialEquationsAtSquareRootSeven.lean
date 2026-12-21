/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Topology.Instances.ZMod
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # A ternary binomial equation at the two square roots of seven -/

namespace MetaMathlibExt
open PadicInt Polynomial Finset Filter Topology
private abbrev Z := ℤ_[3]
private abbrev K := ℚ_[3]
private noncomputable def pow3 (x : Z) := mahlerSeries (p := 3) (fun n : ℕ ↦ x^n)
private lemma small (x : Z) : ‖x‖<1 ↔ toZMod x=0 := by
  rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
private lemma series (x a : Z) (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose a n*x^n) (pow3 x a) := by
  simpa only [pow3,mahlerTerm_apply,mahler_apply,smul_eq_mul] using
    (ContinuousMap.hasSum_apply (hasSum_mahlerSeries (p := 3)
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)) a)
private lemma nat (x : Z) (X : ‖x‖ < 1) (n : ℕ) : pow3 x n=(1+x)^n := by
  rw [pow3,mahlerSeries_apply_nat
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one X) (le_refl n),add_comm (1:Z),add_pow]
  apply sum_congr rfl; intro i I; simp [nsmul_eq_mul,mul_comm]
private lemma add (x a b : Z) (X : ‖x‖ < 1) : pow3 x (a+b)=pow3 x a*pow3 x b := by
  refine denseRange_natCast.induction_on a
    (isClosed_eq ((pow3 x).continuous.comp (continuous_id.add continuous_const))
    ((pow3 x).continuous.mul continuous_const)) ?_
  intro m
  refine denseRange_natCast.induction_on b
    (isClosed_eq ((pow3 x).continuous.comp (continuous_const.add continuous_id))
    (continuous_const.mul (pow3 x).continuous)) ?_
  intro n; rw [← Nat.cast_add,nat _ X,nat _ X,nat _ X,pow_add]
private lemma digitContinuous (k : ℕ) : Continuous (toZModPow (p := 3) k) := by
  apply continuous_of_continuousAt_zero; rw [ContinuousAt,map_zero,Tendsto,Filter.le_def]
  intro s hs
  have H : (0:ZMod (3^k))∈s := mem_of_mem_nhds hs
  apply mem_of_superset (Metric.closedBall_mem_nhds (0:Z) (by positivity : 0<(3:ℝ)^(-(k:ℤ))))
  intro x hx; change toZModPow k x∈s; suffices E : toZModPow k x=0 by rwa [E]
  rw [← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow]; simpa using hx
private lemma modp (x a : Z) (X : ‖x‖ < 1) : toZMod (pow3 x a)=1 := by
  have cont : Continuous (toZMod (p := 3)) := by
    apply continuous_of_continuousAt_zero; rw [ContinuousAt,map_zero]
    apply Filter.tendsto_def.mpr; intro s hs; have H := mem_of_mem_nhds hs
    filter_upwards [Metric.ball_mem_nhds (0:Z) (by norm_num : 0<(1:ℝ))] with z h
    change toZMod z∈s; rw [(small z).mp (mem_ball_zero_iff.mp h)]; exact H
  refine denseRange_natCast.induction_on a
    (isClosed_eq (cont.comp (pow3 x).continuous) continuous_const) ?_
  intro n; rw [nat _ X,map_pow,map_add,map_one,(small _).mp X,add_zero,one_pow]
private lemma powMul (x a b : Z) (X : ‖x‖ < 1) : pow3 (pow3 x a-1) b=pow3 x (a*b) := by
  have h : ‖pow3 x a-1‖<1 := (small _).mpr (by rw [map_sub,map_one,modp x a X,sub_self])
  refine denseRange_natCast.induction_on b
    (isClosed_eq (pow3 _).continuous
      ((pow3 x).continuous.comp (continuous_const.mul continuous_id))) ?_
  intro n; rw [nat _ h,add_sub_cancel]; induction n with
  | zero => simp [show pow3 x 0=1 by simpa using nat _ X 0]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,add x _ _ X]
private lemma finiteDigits (a : Z) (k : ℕ) :
    toZModPow k (pow3 9 a)=(10:ZMod (3^k))^(toZModPow k a).val := by
  have H : ‖(9:Z)‖<1 := (small _).mpr (by rw [map_ofNat]; decide)
  have order (k : ℕ) : (10:ZMod (3^k))^(3^k)=1 := by
    have div (k : ℕ) : (3:ℤ)^(k+1)∣10^(3^k)-1 := by
      induction k with
      | zero => decide
      | succ k ih =>
        obtain ⟨v,V⟩ := ih
        have T : (10:ℤ)^(3^k)=1+3^(k+1)*v := by linarith
        rw [pow_succ (3:ℕ),pow_mul,T]
        refine ⟨v+3^(k+1)*v^2+3^(2*k+1)*v^3,?_⟩
        rw [show 2*k+1=k+k+1 by omega,pow_succ (3:ℤ) (k+k),pow_add]; ring
    have Z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^k)).mpr
      (by exact_mod_cast (pow_dvd_pow (3:ℤ) (Nat.le_succ k)).trans (div k))
    push_cast at Z; exact sub_eq_zero.mp Z
  have c : Continuous (fun x : Z ↦ (10:ZMod (3^k))^(toZModPow k x).val) :=
    (continuous_of_discreteTopology : Continuous
      (fun r : ZMod (3^k) ↦ (10:ZMod (3^k))^r.val)).comp (digitContinuous k)
  refine denseRange_natCast.induction_on a
    (isClosed_eq ((digitContinuous k).comp (pow3 _).continuous) c) ?_
  intro n; rw [nat _ H,map_pow,map_natCast,ZMod.val_natCast,show (1:Z)+9=10 by norm_num,map_ofNat]
  conv_lhs => rw [← Nat.mod_add_div n (3^k),pow_add,pow_mul,order,one_pow,mul_one]
private lemma sqrtUnit : ∃ c : Zˣ, c.val^2=7 ∧ toZMod c.val=1 ∧
    toZModPow 12 c.val=148891 := by
  let f : ℤ[X] := X^2-7
  have E (x : Z) : aeval x f=x^2-7 := by simp [f,map_ofNat]
  have D (x : Z) : aeval x f.derivative=2*x := by simp [f,map_ofNat]
  have N : ‖(2:Z)‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
  have S : ‖(1:Z)^2-7‖<1 := (small _).mpr (by simp only [map_sub,map_pow,map_one,map_ofNat]; decide)
  obtain ⟨c,C,R,_,_⟩ := hensels_lemma (F:=f) (a:=(1:Z))
    (by rw [E,D,mul_one,N,one_pow]; simpa using S)
  rw [E,sub_eq_zero] at C; rw [D,mul_one,N,small,map_sub,map_one,sub_eq_zero] at R
  have U : IsUnit c := PadicInt.isUnit_iff.mpr
    (le_antisymm (norm_le_one _) (le_of_not_gt fun h ↦ by simpa [R] using (small _).mp h))
  have B : IsUnit (c+148891) := PadicInt.isUnit_iff.mpr
    (le_antisymm (norm_le_one _) (le_of_not_gt fun h ↦ by
    have L := (small _).mp h; rw [map_add,map_ofNat,R] at L; revert L; decide +kernel))
  have u := B.map (toZModPow 12); rw [map_add,map_ofNat] at u
  have T := congrArg (toZModPow 12) C; rw [map_pow,map_ofNat] at T
  have L : toZModPow 12 c=148891 := by
    apply sub_eq_zero.mp; apply u.mul_left_inj.mp; rw [zero_mul]
    have cert : (148891:ZMod (3^12))^2=7 := by decide +kernel
    linear_combination T - cert
  exact ⟨U.unit,by rw [U.unit_spec]; exact C,by rw [U.unit_spec]; exact R,
    by rw [U.unit_spec]; exact L⟩

open scoped PowerSeries.WithPiTopology
private local instance ternaryIntegerLinearTopology : IsLinearTopology Z Z := by
  let I (n : ℕ) : Ideal Z := Ideal.span {(3:Z)^n}
  apply IsLinearTopology.mk_of_hasBasis Z (s:=I) (p:=fun _ ↦ True)
  apply (Metric.nhds_basis_closedBall_pow (x:=(0:Z))
    (by norm_num : 0<(3:ℝ)⁻¹) (by norm_num)).congr (fun _ ↦ Iff.rfl)
  intro n _; ext z; rw [mem_closedBall_zero_iff,← zpow_natCast,inv_zpow,← zpow_neg]
  exact norm_le_pow_iff_mem_span_pow z n
private lemma substEval {R S : Type} [CommRing R] [CommRing S] [UniformSpace S] [CompleteSpace S]
    [T2Space S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
    (i : R →+* S) (x : S) (X : PowerSeries.HasEval x) (A B : PowerSeries R)
    (B0 : PowerSeries.HasSubst B) :
    letI : UniformSpace R := ⊥
    let f := PowerSeries.eval₂Hom (φ:=i) (continuous_of_discreteTopology) X
    PowerSeries.HasEval (f B) → f (A.subst B)=PowerSeries.eval₂ i (f B) A := by
  let _ : UniformSpace R := ⊥; let f := PowerSeries.eval₂Hom (φ:=i) continuous_of_discreteTopology X
  change PowerSeries.HasEval (f B) → f (A.subst B)=PowerSeries.eval₂ i (f B) A
  intro W
  have cont : Continuous f := by
    dsimp only [f]; rw [PowerSeries.coe_eval₂Hom]
    exact PowerSeries.continuous_eval₂ (φ:=i) continuous_of_discreteTopology X
  have sub : Continuous (PowerSeries.subst B : PowerSeries R → PowerSeries R) :=
    MvPowerSeries.continuous_subst B0.const
  apply congrFun (PowerSeries.eval₂_unique (φ:=i) continuous_of_discreteTopology W
    (cont.comp sub) ?_) A
  intro p
  dsimp only [Function.comp_apply]; rw [PowerSeries.subst_coe B0]
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,eval₂_add,ha,hb]
  | monomial n a =>
    rw [Polynomial.aeval_monomial,map_mul,map_pow,Polynomial.eval₂_monomial]
    change f (PowerSeries.C a)*_=i a*_
    rw [show f (PowerSeries.C a)=i a from by dsimp only [f]; rw [PowerSeries.coe_eval₂Hom,
      PowerSeries.eval₂_C]]
private noncomputable abbrev p3 : Z := 3
private lemma p3small : ‖p3‖<1 := (small _).mpr (by rw [show p3=3 by rfl,map_ofNat]; decide)
private lemma invBound (n : ℕ) (N : n ≠ 0) (k : ℕ) (B : multiplicity 3 n ≤ k) :
    ‖(3:K)^k/(n:K)‖≤1 := by
  rw [norm_div,show ‖(3:K)^k‖=(3:ℝ)^(-(k:ℤ)) from Padic.norm_p_pow (p := 3) k,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr N),Padic.valuation_natCast]
  rw [div_le_one (by positivity)]; apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤3); omega
private noncomputable def exC (n : ℕ) : Z := ⟨(3:K)^n/(n.factorial:K),by
  change ‖(3:K)^n/(n.factorial:K)‖≤1; apply invBound _ (Nat.factorial_ne_zero n)
  by_cases N : n=0
  · subst n; simp
  · have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 N; omega⟩
private noncomputable def logC (n : ℕ) : Z := if N : n=0 then 0 else
  ⟨(-1:K)^(n+1)*(3^(n-1)/(n:K)),by
    change ‖(-1:K)^(n+1)*(3^(n-1)/(n:K))‖≤1
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    apply invBound _ N
    have T := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 N
    have B : multiplicity 3 n≤multiplicity 3 n.factorial :=
      (multiplicity_dvd_iff_le (Nat.factorial_ne_zero n)).mp
      (dvd_trans (pow_multiplicity_dvd ..) (Nat.dvd_factorial (Nat.pos_of_ne_zero N) le_rfl))
    omega⟩
private noncomputable def exPS : PowerSeries Z := PowerSeries.mk exC
private noncomputable def logPS : PowerSeries Z := PowerSeries.mk logC
private lemma PSidentity : exPS.subst logPS=1+3*PowerSeries.X := by
  let i := PadicInt.Coe.ringHom (p := 3)
  have ex : PowerSeries.map i exPS=PowerSeries.rescale (3:K) (PowerSeries.exp K) := by
    ext n; rw [PowerSeries.coeff_map,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,exPS,
      PowerSeries.coeff_mk]
    change (3:K)^n/(n.factorial:K)=_; simp only [map_div₀,map_one,map_natCast]; ring
  have lg : PowerSeries.map i logPS=(3:K)⁻¹ • PowerSeries.rescale (3:K) (PowerSeries.log K) := by
    ext n; rw [PowerSeries.coeff_map,PowerSeries.coeff_smul,PowerSeries.coeff_rescale,
      PowerSeries.coeff_log,logPS,PowerSeries.coeff_mk]
    dsimp only [i,PadicInt.Coe.ringHom_apply]; cases n with
    | zero => simp [logC]
    | succ n =>
      simp only [logC,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      simp only [map_div₀,map_pow,map_neg,map_one,map_natCast,smul_eq_mul]
      push_cast; rw [pow_succ (3:K) n]; ring
  have B0 : PowerSeries.HasSubst logPS := .of_constantCoeff_zero'
    (by simp [logPS,logC,← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  let X : PowerSeries K := PowerSeries.X
  have hx : PowerSeries.HasSubst ((3:K) • (PowerSeries.X:PowerSeries K)) :=
    PowerSeries.HasSubst.smul_X' (3:K)
  have hL : PowerSeries.HasSubst ((3:K)⁻¹ • PowerSeries.rescale (3:K) (PowerSeries.log K)) :=
    .of_constantCoeff_zero' (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale,PowerSeries.coeff_log])
  apply PowerSeries.map_injective i Subtype.val_injective
  have ms : (PowerSeries.map i) (exPS.subst logPS)=
      ((PowerSeries.map i) exPS).subst ((PowerSeries.map i) logPS) :=
    PowerSeries.map_subst B0 exPS
  rw [ms,ex,lg,map_add,map_one,map_mul,map_ofNat,PowerSeries.map_X]
  rw [PowerSeries.rescale_eq_subst (3:K) (PowerSeries.exp K),
    PowerSeries.subst_comp_subst_apply hx hL,
    PowerSeries.subst_smul hL,PowerSeries.subst_X hL,smul_smul,
    mul_inv_cancel₀ (by norm_num : (3:K)≠0),one_smul,
    PowerSeries.rescale_eq_subst,← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hx,
    PowerSeries.subst_exp_log,
    PowerSeries.subst_add hx,PowerSeries.subst_X hx]
  rw [show PowerSeries.subst ((3:K) • (PowerSeries.X:PowerSeries K)) 1=1 from by
    rw [← PowerSeries.coe_substAlgHom hx]; exact map_one _]
  simp [Algebra.smul_def,map_ofNat]
private lemma evSeries (A : PowerSeries Z) (x : Z) (H : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n A*x^n) (PowerSeries.eval₂ (RingHom.id Z) x A) :=
  PowerSeries.hasSum_eval₂ continuous_id (tendsto_pow_atTop_nhds_zero_of_norm_lt_one H) A
private lemma evalExp (x : Z) (H : ‖x‖ < 1) :
    ((PowerSeries.eval₂ (RingHom.id Z) x exPS:Z):K)=NormedSpace.exp (3*(x:K)) := by
  have T := (evSeries exPS x H).map PadicInt.Coe.ringHom (by exact continuous_subtype_val)
  rw [NormedSpace.exp_eq_tsum_div]; symm; apply HasSum.tsum_eq; apply T.congr_fun; intro n
  dsimp only [Function.comp_apply]; rw [exPS,PowerSeries.coeff_mk,map_mul,map_pow]
  change (3*(x:K))^n/(n.factorial:K)=(3^n/(n.factorial:K))*(x:K)^n
  rw [mul_pow]; ring
private lemma evalLog :
    ((PowerSeries.eval₂ (RingHom.id Z) p3 logPS:Z):K)=NormedSpace.log (10:K)/3 := by
  let l := PowerSeries.eval₂ (RingHom.id Z) p3 logPS
  have T := ((evSeries logPS p3 p3small).map PadicInt.Coe.ringHom
    (by exact continuous_subtype_val)).mul_left (3:K)
  apply (eq_div_iff (by norm_num : (3:K)≠0)).mpr; rw [mul_comm,NormedSpace.log_eq_tsum K]; symm
  apply HasSum.tsum_eq; apply T.congr_fun
  intro n
  dsimp only [Function.comp_apply]
  rw [logPS,PowerSeries.coeff_mk,map_mul,map_pow]; rcases n with _|n
  · simp [logC]
  · symm; change 3*((logC (n+1):K)*(p3:K)^(n+1))=_
    dsimp only [logC,dite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
    change 3*(((-1:K)^(n+1+1)*(3^n/((n+1:ℕ):K)))*3^(n+1))=_; push_cast
    rw [show (10:K)-1=3*3 by norm_num,mul_pow]; simp only [pow_succ (3:K) n,smul_eq_mul]; ring

private noncomputable abbrev eva (x : Z) (F : PowerSeries Z) := PowerSeries.eval₂ (RingHom.id Z) x F
private lemma substValue {R S : Type} [CommRing R] [CommRing S] [UniformSpace S] [CompleteSpace S]
    [T2Space S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsLinearTopology S S]
    (i : R →+* S) (x : S) (X : PowerSeries.HasEval x) (A B : PowerSeries R)
    (B0 : PowerSeries.HasSubst B) :
    let val (y : S) (G : PowerSeries R) := ∑' j, i (PowerSeries.coeff j G)*y^j
    PowerSeries.HasEval (val x B) → val x (A.subst B)=val (val x B) A := by
  let _ : UniformSpace R := ⊥
  let val (y : S) (G : PowerSeries R) := ∑' j, i (PowerSeries.coeff j G)*y^j
  let f := PowerSeries.eval₂Hom (φ:=i) continuous_of_discreteTopology X
  have h (z : S) (Z : PowerSeries.HasEval z) (F : PowerSeries R) :
      val z F=PowerSeries.eval₂ i z F :=
    (PowerSeries.hasSum_eval₂ continuous_of_discreteTopology Z F).tsum_eq
  have e (F : PowerSeries R) : val x F=f F := by
    rw [h x X]; exact congrFun (PowerSeries.coe_eval₂Hom ..).symm F
  change PowerSeries.HasEval (val x B) → val x (A.subst B)=val (val x B) A
  intro T
  rw [e] at T; rw [e,e,h _ T]; exact substEval i x X A B B0 T
private lemma powerSmall : ‖eva p3 logPS‖<1 := by
  let g (j : ℕ) := PowerSeries.coeff (j+1) logPS*p3^j
  have S : Summable g :=
    (summable_geometric_of_lt_one (norm_nonneg p3) p3small).of_norm_bounded fun j ↦ by
    dsimp only [g]; rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_le_one _)
  have H := (evSeries logPS p3 p3small).tsum_eq
  change ‖PowerSeries.eval₂ (RingHom.id Z) p3 logPS‖<1
  rw [← H,← (evSeries logPS p3 p3small).summable.sum_add_tsum_nat_add 1,Finset.sum_range_one]
  rw [show PowerSeries.coeff 0 logPS=0 by simp [logPS,logC],zero_mul,zero_add]
  have E : (∑' k, PowerSeries.coeff (k+1) logPS*p3^(k+1))=(∑' k,g k)*p3 := by
    rw [← S.tsum_mul_right]; apply tsum_congr; intro k; dsimp only [g]; rw [pow_succ,mul_assoc]
  rw [E,norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans_lt p3small
private lemma expInterp (a : Z) : (pow3 9 a:K)=NormedSpace.exp ((a:K)*NormedSpace.log (10:K)) := by
  let l := eva p3 logPS; have L : ‖l‖<1 := powerSmall
  have H : ‖(9:Z)‖<1 := (small _).mpr (by rw [map_ofNat]; decide)
  have bound (z : Z) : ‖z*l‖<1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans_lt L
  have V : eva l exPS=10 := by
    have sub := substValue (RingHom.id Z) p3
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p3small) exPS logPS
      (PowerSeries.HasSubst.of_constantCoeff_zero'
        (by simp [logPS,logC,← PowerSeries.coeff_zero_eq_constantCoeff_apply]))
    dsimp only [RingHom.id_apply] at sub; rw [(evSeries logPS p3 p3small).tsum_eq,PSidentity] at sub
    have T := sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one L)
    rw [(evSeries _ p3 p3small).tsum_eq,(evSeries _ l L).tsum_eq] at T
    let f := PowerSeries.eval₂Hom (φ:=RingHom.id Z) continuous_id
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p3small)
    have eq (s : PowerSeries Z) : eva p3 s=f s := congrFun (PowerSeries.coe_eval₂Hom ..).symm s
    change eva p3 (1+3*PowerSeries.X)=eva l exPS at T
    rw [← T,eq,map_add,map_one,map_mul,map_ofNat,← eq]
    change 1+3*PowerSeries.eval₂ _ _ PowerSeries.X=10
    rw [PowerSeries.eval₂_X]; norm_num [p3]
  let f (z : Z) := eva (z*l) exPS
  have eq (z : Z) : f z=∑' j, exC j*(z*l)^j := by
    dsimp only [f,eva]
    simpa only [exPS,PowerSeries.coeff_mk] using (evSeries exPS _ (bound z)).tsum_eq.symm
  have cont : Continuous f := by
    simp_rw [funext eq]; apply continuous_tsum (u:=fun j ↦ ‖l‖^j) (fun _ ↦ by fun_prop)
      (summable_geometric_of_lt_one (norm_nonneg _) L)
    intro j x; rw [norm_mul,norm_pow,norm_mul]
    apply (mul_le_of_le_one_left (by positivity) (norm_le_one _)).trans
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)) _
  have natPow (n : ℕ) : exPS^n=PowerSeries.rescale (n:Z) exPS := by
    let i := PadicInt.Coe.ringHom (p := 3); apply PowerSeries.map_injective i Subtype.val_injective
    have ex : PowerSeries.map i exPS=PowerSeries.rescale (3:K) (PowerSeries.exp K) := by
      ext k; rw [PowerSeries.coeff_map,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,exPS,
        PowerSeries.coeff_mk]
      change (3:K)^k/(k.factorial:K)=_; simp only [map_div₀,map_one,map_natCast]; ring
    rw [map_pow,← PowerSeries.rescale_map,ex,← map_pow,PowerSeries.exp_pow_eq_rescale_exp,
      map_natCast]
    change ((PowerSeries.rescale (3:K)).comp (PowerSeries.rescale (n:K))) _=
      ((PowerSeries.rescale (n:K)).comp (PowerSeries.rescale (3:K))) _
    rw [← PowerSeries.rescale_mul,← PowerSeries.rescale_mul,mul_comm]
  have F (z : Z) : pow3 9 z=f z := by
    refine denseRange_natCast.induction_on (p:=fun z : Z ↦ pow3 9 z=f z) z
      (isClosed_eq (pow3 _).continuous cont) ?_
    intro n
    rw [nat _ H,show 1+(9:Z)=10 by norm_num,← V]
    let ev := PowerSeries.eval₂Hom (φ:=RingHom.id Z) continuous_id
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one L)
    have Q (s : PowerSeries Z) : eva l s=ev s := congrFun (PowerSeries.coe_eval₂Hom ..).symm s
    rw [Q,← map_pow,natPow,← Q,eq]; dsimp only [eva]; rw [← (evSeries _ l L).tsum_eq]
    apply tsum_congr; intro k
    rw [PowerSeries.coeff_rescale,exPS,PowerSeries.coeff_mk,mul_pow]; ring
  rw [F]; change ((eva ((a:Z)*l) exPS:Z):K)=_; rw [evalExp _ (bound a)]; congr 1
  change 3*((a:K)*(l:K))=_; rw [show (l:K)=_ from evalLog]; ring

/-- **The two square roots of seven give reciprocal ternary binomial solutions.**
For $a\in\mathbb Z_3$ and $z\in3\mathbb Z_3$, define $(1+z)^a$ by the convergent binomial series
$\sum_n\binom{a}{n}z^n$. There is a $c\in\mathbb Z_3$ with $c^2=7$ and $c\equiv1\pmod3$ such that
the equations $(1+x)^c=10$ and $(1+y)^{-c}=10$ have unique solutions $x$ and $y$ in $3\mathbb Z_3$,
respectively, with $v_3(x)=v_3(y)=2$. These solutions satisfy $(1+x)(1+y)=1$ and, in
$\mathbb Q_3$, $1+x=\exp(\log(10)/c)$. Moreover $x\equiv1926\pmod{3^8}$, and the two offsets are
$60975$ and $393516$, respectively, modulo $3^{12}$.

Source: K. Conrad, [*Hensel's lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Example 8.6, pp. 17–18, for the positive exponent and residue 1926 modulo $3^8$.
The reciprocal branch, exponential formula and higher residues are derived here. -/
public theorem the_two_ternary_binomial_equations_with_exponents_plus_and_minus_square_root_seven :
    ∃ c x y : ℤ_[3], c^2=7 ∧ toZMod c=1 ∧ x.valuation=2 ∧ y.valuation=2 ∧
      toZModPow 8 x=1926 ∧ toZModPow 12 x=60975 ∧ toZModPow 12 y=393516 ∧
      (1+x)*(1+y)=1 ∧ 1+(x:ℚ_[3])=NormedSpace.exp (NormedSpace.log (10:ℚ_[3])/(c:ℚ_[3])) ∧
      ∀ z : ℤ_[3], (toZMod z=0 ∧ HasSum (fun n : ℕ ↦ Ring.choose c n*z^n) 10 ↔ z=x) ∧
        (toZMod z=0 ∧ HasSum (fun n : ℕ ↦ Ring.choose (-c) n*z^n) 10 ↔ z=y) := by
  obtain ⟨c,C,R,V⟩ := sqrtUnit
  have h9 : ‖(9:Z)‖<1 := (small _).mpr (by rw [map_ofNat]; decide)
  let sol (u : Zˣ) := pow3 9 u⁻¹.val-1
  have H (u : Zˣ) (z : Z) :
      (toZMod z=0 ∧ HasSum (fun n : ℕ ↦ Ring.choose u.val n*z^n) 10) ↔ z=sol u := by
    constructor
    · rintro ⟨Z0,S⟩; have X := (small _).mpr Z0; have W := S.unique (series z u.val X)
      have B := powMul z u.val u⁻¹.val X; rw [← W,u.mul_inv] at B
      rw [show (10:Z)-1=9 by norm_num] at B; rw [show (1:Z)=((1:ℕ):Z) by simp,nat _ X] at B
      dsimp only [sol]; linear_combination -B
    · rintro rfl; have B := powMul 9 u⁻¹.val u.val h9; rw [u.inv_mul] at B
      rw [show (1:Z)=((1:ℕ):Z) by simp,nat _ h9] at B; norm_num at B
      have X : toZMod (sol u)=0 := by dsimp only [sol]; rw [map_sub,map_one,modp _ _ h9,sub_self]
      refine ⟨X,?_⟩; rw [← B]; exact series _ _ ((small _).mpr X)
  let x := sol c; let y := sol (-c)
  have neg : (-c)⁻¹.val= -c⁻¹.val := by simp
  have dig (u : Zˣ) : toZModPow 12 (sol u)=(10:ZMod (3^12))^(toZModPow 12 u⁻¹.val).val-1 := by
    dsimp only [sol]; rw [map_sub,map_one,finiteDigits]
  have inv : toZModPow 12 c⁻¹.val=(((148891:ZMod (3^12))⁻¹)) := by
    have e := congrArg (toZModPow 12) c.mul_inv; rw [map_mul,map_one,V] at e
    have U : IsUnit (148891:ZMod (3^12)) := V ▸ c.isUnit.map (toZModPow 12)
    apply U.mul_right_inj.mp; exact e.trans (ZMod.mul_inv_of_unit _ U).symm
  have X : toZModPow 12 x=60975 := by rw [show x=sol c from rfl,dig,inv]; decide +kernel
  have Y : toZModPow 12 y=393516 := by
    rw [show y=sol (-c) from rfl,dig,neg,map_neg,inv]; decide +kernel
  have cut (z : Z) (v : ℕ) (e : toZModPow 12 z=v) (k : ℕ) (h : k≤12) : toZModPow k z=v := by
    rw [← cast_toZModPow k 12 h,e,ZMod.cast_natCast (pow_dvd_pow _ h)]
  have val (z : Z) (v : ℕ) (e : toZModPow 12 z=v) (M : (v:ZMod (3^3))≠0)
      (N : (v:ZMod (3^2))=0) : z.valuation=2 := by
    have A := cut z v e 2 (by decide); have B := cut z v e 3 (by decide)
    have nz : z≠0 := fun h ↦ M (B.symm.trans (h ▸ map_zero _))
    have test (k : ℕ) : k≤z.valuation ↔ toZModPow k z=0 := by
      rw [← mem_span_pow_iff_le_valuation _ nz,← ker_toZModPow,RingHom.mem_ker]
    have l := (test 2).mpr (A.trans N)
    have u : ¬3≤z.valuation := fun h ↦ M (B.symm.trans ((test 3).mp h)); omega
  refine ⟨c.val,x,y,C,R,val x 60975 X (by decide) (by decide),
    val y 393516 Y (by decide) (by decide),
    (cut x 60975 X 8 (by decide)).trans (by decide),X,Y,?_,?_,fun z ↦ ⟨H c z,H (-c) z⟩⟩
  · change (1+(pow3 9 c⁻¹.val-1))*(1+(pow3 9 (-c)⁻¹.val-1))=1
    rw [add_sub_cancel,add_sub_cancel,neg,← add _ _ _ h9,add_neg_cancel]; simpa using nat (9:Z) h9 0
  · change 1+((pow3 9 c⁻¹.val-1:Z):K)=_
    rw [PadicInt.coe_sub,PadicInt.coe_one,add_sub_cancel,expInterp]
    congr 1
    rw [div_eq_inv_mul]; congr 1; exact eq_inv_of_mul_eq_one_left
      (by exact_mod_cast congrArg PadicInt.Coe.ringHom c.inv_mul)

end MetaMathlibExt
