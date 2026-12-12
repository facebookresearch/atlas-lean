/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IrrationalIncrements
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Filter Topology Finset

/-- The integer lattice points in the closed square with center zero and half-side length r. -/
public def squareDilationPoints (r : ℝ) : Finset (ℤ × ℤ) :=
  (Icc ⌈-r⌉ ⌊r⌋) ×ˢ (Icc ⌈-r⌉ ⌊r⌋)
/-- The signed excess over the area, divided by the half-side length. -/
public def squareDilationError (r : ℝ) : ℝ := ((squareDilationPoints r).card-4*r^2)/r
private def model (r : ℝ) := 4-8*Int.fract r
private lemma card (r : ℝ) (hr : 0 ≤ r) : (squareDilationPoints r).card=(2*⌊r⌋₊+1)^2 := by
  rw [squareDilationPoints,card_product,Int.card_Icc,Int.ceil_neg,← pow_two]
  congr 1; have h := Int.floor_nonneg.mpr hr
  rw [← Int.natCast_floor_eq_floor hr] at *; omega
private lemma errorEq (r : ℝ) (hr : 0 < r) :
    squareDilationError r=model r+(1-2*Int.fract r)^2/r := by
  rw [squareDilationError,card _ hr.le]; dsimp only [model]
  rw [Int.fract,← Int.natCast_floor_eq_floor hr.le]
  push_cast; field_simp; ring
private lemma delta (θ : ℝ) (ht : 0 < θ) : Tendsto (fun n : ℕ ↦
    squareDilationError ((n+1:ℕ)*θ)-model ((n+1:ℕ)*θ)) atTop (𝓝 0) := by
  have inf := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (inf.atTop_mul_const ht)
  apply squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) z
  · rw [errorEq _ (by positivity),add_sub_cancel_left]; positivity
  · rw [errorEq _ (by positivity),add_sub_cancel_left]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Int.fract_nonneg (((n+1:ℕ):ℝ)*θ); have l := Int.fract_lt_one (((n+1:ℕ):ℝ)*θ)
    nlinarith [mul_nonneg h (sub_nonneg.mpr l.le)]
private def freq (P : ℕ → Prop) (N : ℕ) : ℝ := by classical exact ((range N).filter P).card/(N:ℝ)
private lemma freqMono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) : freq P N≤freq Q N := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast card_le_card ((range N).monotone_filter_right fun n _ ↦ h n)
private lemma freqEvent {P Q : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n → Q n) :
    ∃ C : ℝ, ∀ N, freq P N≤freq Q N+C/N := by
  classical
  obtain ⟨k,hk⟩ := eventually_atTop.mp h; refine ⟨k,fun N ↦ ?_⟩
  rw [freq,freq,← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : (range N).filter P ⊆ (range N).filter Q ∪ range k := by
    intro n hn; obtain ⟨nn,p⟩ := mem_filter.mp hn
    by_cases hnk : n<k
    · exact mem_union_right _ (mem_range.mpr hnk)
    · exact mem_union_left _ (mem_filter.mpr ⟨nn,hk n (by omega) p⟩)
  have u := card_union_le ((range N).filter Q) (range k)
  rw [card_range] at u
  exact_mod_cast (card_le_card sub).trans u
private lemma freqNot (P : ℕ → Prop) {N : ℕ} (h : 0 < N) : freq (fun n ↦ ¬P n) N=1-freq P N := by
  classical
  have e := card_filter_add_card_filter_not (s:=range N) (p:=P)
  rw [card_range] at e
  have er := congrArg (Nat.cast : ℕ → ℝ) e; push_cast at er
  have er' : freq P N + freq (fun n ↦ ¬P n) N = 1 := by
    unfold freq; rw [← add_div,div_eq_one_iff_eq (by exact_mod_cast h.ne')]
    convert! er using 2; congr!
  linarith only [er']
private def clip (t : ℝ) := max 0 (min 1 t)
private lemma fracLess (θ : ℝ) (irr : Irrational θ) (t : ℝ) :
    Tendsto (freq fun n ↦ Int.fract (((n+1:ℕ):ℝ)*θ)<t) atTop (𝓝 (clip t)) := by
  classical
  by_cases lo : t≤0
  · have eq : ∀ n : ℕ, ¬Int.fract (((n+1:ℕ):ℝ)*θ)<t :=
      fun n ↦ not_lt.mpr (lo.trans (Int.fract_nonneg _))
    rw [show clip t=0 by simp [clip,min_eq_right (by linarith : t≤1),lo]]
    convert (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))) using 1
    funext N; simp only [freq,Finset.filter_false_of_mem (fun n _ ↦ eq n),
      Finset.card_empty,Nat.cast_zero,zero_div]
  by_cases hi : 1≤t
  · have eq : ∀ n : ℕ, Int.fract (((n+1:ℕ):ℝ)*θ)<t := fun _ ↦ (Int.fract_lt_one _).trans_le hi
    rw [show clip t=1 by simp [clip,min_eq_left hi]]
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    unfold freq; rw [Finset.filter_true_of_mem (fun i _ ↦ eq i),card_range,
      div_self (by exact_mod_cast hN.ne')]
  have rot : Real.UniformlyDistributedModOne (fun n : ℕ ↦ ((n+1:ℕ):ℝ)*θ) := by
    apply Real.uniformlyDistributedModOne_of_tendsto_sub irr
    convert (tendsto_const_nhds (x:=θ) (f:=atTop (α:=ℕ))) using 1; funext n; push_cast; ring
  rw [show clip t=t by simp [clip,min_eq_right (not_le.mp hi).le,max_eq_right (not_le.mp lo).le]]
  have H := rot 0 t le_rfl (not_le.mp lo) (not_le.mp hi).le
  simp only [Int.fract_nonneg,true_and,sub_zero] at H
  apply H.congr; intro n; unfold freq; congr!
private def F (t : ℝ) := 1-clip ((4-t)/8)
private lemma modelCdf (θ : ℝ) (irr : Irrational θ) (t : ℝ) :
    Tendsto (freq fun n ↦ model (((n+1:ℕ):ℝ)*θ)≤t) atTop (𝓝 (F t)) := by
  apply (tendsto_const_nhds.sub (fracLess θ irr ((4-t)/8))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [← freqNot _ hN]; apply congrArg (fun P ↦ freq P N); funext n; apply propext
  dsimp only [model]; constructor <;> intro h <;> linarith
private lemma transferred {x v : ℕ → ℝ} (h : Tendsto (fun n ↦ x n - v n) atTop (𝓝 0))
    (law : ∀ t, Tendsto (freq fun n ↦ v n ≤ t) atTop (𝓝 (F t))) (t : ℝ) (strict : Bool) :
    Tendsto (freq fun n ↦ if strict then x n<t else x n≤t) atTop (𝓝 (F t)) := by
  have cont : Continuous F := by unfold F clip; fun_prop
  apply tendsto_order.mpr; constructor
  · intro l hl
    obtain ⟨a,ha,la⟩ : ∃ a<t,l<F a := by
      have near := (tendsto_order.mp (cont.continuousAt.tendsto.mono_left
         (nhdsWithin_le_nhds : 𝓝[<] t≤𝓝 t))).1 l hl
      exact (show ∀ᶠ a : ℝ in 𝓝[<] t,a<t from self_mem_nhdsWithin).and near |>.exists
    have sub : ∀ᶠ n : ℕ in atTop,v n≤a → if strict then x n<t else x n≤t := by
      filter_upwards [(tendsto_order.mp h).2 (t-a) (by linarith)] with n hn hle
      cases strict <;> simp <;> linarith
    obtain ⟨C,hC⟩ := freqEvent sub
    have lim := (law a).sub ((tendsto_const_nhds (x:=C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [(tendsto_order.mp lim).1 l (by linarith)] with N hh
    have e := hC N; linarith
  · intro l hl
    obtain ⟨b,hb,bl⟩ : ∃ b>t,F b<l := by
      have near := (tendsto_order.mp (cont.continuousAt.tendsto.mono_left
         (nhdsWithin_le_nhds : 𝓝[>] t≤𝓝 t))).2 l hl
      exact (show ∀ᶠ b : ℝ in 𝓝[>] t,t<b from self_mem_nhdsWithin).and near |>.exists
    have sub : ∀ᶠ n : ℕ in atTop,(if strict then x n<t else x n≤t) → v n≤b := by
      filter_upwards [(tendsto_order.mp h).1 (t-b) (by linarith)] with n hn hle
      cases strict <;> simp at hle <;> linarith
    obtain ⟨C,hC⟩ := freqEvent sub
    have lim := (law b).add ((tendsto_const_nhds (x:=C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [(tendsto_order.mp lim).2 l (by linarith)] with N hh
    have e := hC N; linarith
private lemma interval (θ : ℝ) (ht : 0 < θ) (irr : Irrational θ) (a b : ℝ)
    (ha : -4 ≤ a) (ab : a ≤ b) (hb : b ≤ 4) :
    Tendsto (freq fun n ↦ squareDilationError (((n+1:ℕ):ℝ)*θ) ∈ Set.Icc a b) atTop
      (𝓝 ((b-a)/8)) := by
  classical
  let x (n : ℕ) := squareDilationError (((n+1:ℕ):ℝ)*θ)
  have le := transferred (delta θ ht) (modelCdf θ irr) b false
  have lt := transferred (delta θ ht) (modelCdf θ irr) a true
  change Tendsto (freq fun n ↦ x n≤b) _ _ at le; change Tendsto (freq fun n ↦ x n<a) _ _ at lt
  have cdf (t : ℝ) (l : -4≤t) (u : t≤4) : F t=(t+4)/8 := by
    simp only [F,clip,min_eq_right (by linarith : (4-t)/8≤1),
      max_eq_right (by linarith : 0≤(4-t)/8)]; ring
  rw [← show F b-F a=(b-a)/8 by rw [cdf a ha (by linarith),cdf b (by linarith) hb]; ring]
  apply (le.sub lt).congr; intro N
  have incl : (range N).filter (fun n ↦ x n<a) ⊆ (range N).filter (fun n ↦ x n≤b) :=
    (range N).monotone_filter_right fun n _ hx ↦ hx.le.trans ab
  have e : (range N).filter (fun n ↦ x n∈Set.Icc a b) =
      (range N).filter (fun n ↦ x n≤b) \ (range N).filter (fun n ↦ x n<a) := by ext i; simp; grind
  change freq _ N-freq _ N=freq (fun n ↦ x n∈Set.Icc a b) N
  unfold freq
  simp only [← sub_div]; congr 1
  convert (congrArg (fun s : Finset ℕ ↦ (s.card:ℝ)) e).symm using 1
  · rw [card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl)]
  · congr!

private lemma periodicMean {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) (per : ∀ n, g (n + k) = g n) :
    Tendsto (fun N : ℕ ↦ (∑ n∈range N,g n)/(N:ℝ)) atTop (𝓝 ((∑ n∈range k,g n)/k)) := by
  have sums (x y : ℕ) : (∑ n∈range (k*x+y),g n)=x*(∑ n∈range k,g n)+∑ n∈range y,g n := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [show k*(x+1)+y=k+(k*x+y) by ring,sum_range_add]; simp_rw [Nat.add_comm k,per]
      rw [ih]; push_cast; ring
  let B := ∑ n∈range k,|g n|
  have z := (tendsto_const_nhds (x:=2*B)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ z
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have mod := Nat.mod_lt N hk; have d := Nat.mod_add_div N k
  have hreal : ((N%k:ℕ):ℝ)+k*((N/k:ℕ):ℝ)=N := by exact_mod_cast d
  have hh := sums (N/k) (N%k); rw [Nat.add_comm (k*(N/k)),d] at hh
  have kr : 0<(k:ℝ) := by exact_mod_cast hk
  have nr : 0<(N:ℝ) := by exact_mod_cast hN
  have R : |∑ n∈range (N%k),g n|≤B := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact sum_le_sum_of_subset_of_nonneg (range_mono mod.le) (fun _ _ _ ↦ abs_nonneg _)
  have S : |∑ n∈range k,g n|≤B := Finset.abs_sum_le_sum_abs ..
  let A := ∑ n∈range k,g n; let r := ∑ n∈range (N%k),g n
  have eq : (∑ n∈range N,g n)/(N:ℝ)-A/k = (r-(N%k:ℕ)/k*A)/N := by
    rw [hh]; change ((N/k:ℕ)*A+r)/(N:ℝ)-A/k = _
    field_simp; linear_combination A*hreal
  rw [Real.norm_eq_abs,eq,abs_div,abs_of_pos nr]; apply div_le_div_of_nonneg_right _ nr.le
  have m : 0≤((N%k:ℕ):ℝ)/(k:ℝ) := by positivity
  have M : ((N%k:ℕ):ℝ)/(k:ℝ)≤1 := (div_le_one kr).mpr (by exact_mod_cast mod.le)
  calc _ ≤ |r|+|((N%k:ℕ):ℝ)/(k:ℝ)*A| := abs_sub _ _
       _ ≤ B+B := by
         rw [abs_mul,abs_of_nonneg m]; gcongr
         exact le_trans (mul_le_mul_of_nonneg_right M (abs_nonneg A)) (by simpa using S)
       _ = _ := by ring

private lemma rationalMean {h k : ℕ} (hp : 0 < h) (hk : 0 < k) (cop : h.Coprime k)
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun N : ℕ ↦ (∑ n∈range N,g (squareDilationError (((n+1:ℕ):ℝ)*(h/k))))/(N:ℝ)) atTop
      (𝓝 ((∑ j∈range k,g (4-8*(j:ℝ)/k))/(k:ℝ))) := by
  classical
  let residueNonzero : NeZero k := ⟨hk.ne'⟩
  let c (j : ℕ) := 4-8*(j:ℝ)/k
  let seq (n : ℕ) := ((n+1)*h)%k
  let θ : ℝ := h/k
  have thetaPos : 0 < θ := div_pos (by exact_mod_cast hp) (by exact_mod_cast hk)
  have modelEq (n : ℕ) : model (((n+1:ℕ):ℝ)*θ)=c (seq n) := by
    rw [model,show ((n+1:ℕ):ℝ)*θ = (((n+1)*h:ℕ):ℝ)/k by dsimp [θ]; push_cast; ring,
      Int.fract_div_natCast_eq_div_natCast_mod]; dsimp [seq,c]; ring
  let err (n : ℕ) := squareDilationError (((n+1:ℕ):ℝ)*θ)-c (seq n)
  have lim : Tendsto err atTop (𝓝 0) := by simpa only [modelEq,err] using delta θ thetaPos
  have close : Tendsto
      (fun n ↦ g (squareDilationError (((n+1:ℕ):ℝ)*θ))-g (c (seq n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr; intro ε he
    have each (i : Fin k) : ∀ᶠ n in atTop, dist (g (err n+c i)-g (c i)) 0<ε := by
      have l := (hg.continuousAt.tendsto.comp (lim.add_const (c i))).sub_const (g (c i))
      have hl : Tendsto (fun n : ℕ ↦ g (err n+c i)-g (c i)) atTop (𝓝 (0:ℝ)) := by
        simpa only [zero_add,sub_self,Function.comp_def] using l
      exact Metric.tendsto_nhds.mp hl ε he
    filter_upwards [Filter.eventually_all.mpr each] with n hn
    simpa only [err,sub_add_cancel] using hn (⟨seq n,Nat.mod_lt _ hk⟩ : Fin k)
  have per (n : ℕ) : seq (n+k)=seq n := by
    dsimp [seq]; rw [show (n+k+1)*h=(n+1)*h+h*k by ring,Nat.add_mul_mod_self_right]
  have init : (∑ i∈range k,g (c (seq i)))=∑ i∈range k,g (c i) := by
    apply sum_nbij' seq (fun j ↦ ((((j:ZMod k) * ↑(ZMod.unitOfCoprime h cop)⁻¹)-1).val))
    · exact fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hk)
    · exact fun _ _ ↦ mem_range.mpr (ZMod.val_lt _)
    · intro i hi
      have u : (h:ZMod k) * (↑(ZMod.unitOfCoprime h cop)⁻¹ : ZMod k)=1 :=
        (ZMod.unitOfCoprime h cop).mul_inv
      have e : ((seq i:ZMod k) * ↑(ZMod.unitOfCoprime h cop)⁻¹)-1=(i:ZMod k) := by
        dsimp [seq]; simp only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        rw [mul_assoc,u,mul_one,add_sub_cancel_right]
      rw [e,ZMod.val_natCast_of_lt (mem_range.mp hi)]
    · intro j hj
      let t : ZMod k := (j:ZMod k)*↑(ZMod.unitOfCoprime h cop)⁻¹-1
      have u : (↑(ZMod.unitOfCoprime h cop)⁻¹ : ZMod k) * h=1 := Units.inv_mul _
      have eq : ((seq t.val:ℕ):ZMod k)=(j:ZMod k) := by
        simp only [seq,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
          ZMod.natCast_zmod_val,t,sub_add_cancel,mul_assoc,u,mul_one]
      have hval : seq t.val < k := Nat.mod_lt _ hk
      simpa only [ZMod.val_natCast_of_lt hval,ZMod.val_natCast_of_lt (mem_range.mp hj)] using
        congrArg ZMod.val eq
    · intros; rfl
  have main := periodicMean hk (fun n ↦ g (c (seq n))) (fun n ↦ congrArg (fun j ↦ g (c j)) (per n))
  rw [init] at main
  convert close.cesaro.add main using 1
  · funext N; simp only [sum_sub_distrib]; ring
  · simp [c]

/-- **Irrational square dilations have a uniform signed lattice-point error law.**
Divide the excess of the number of lattice points over the area by the dilation radius. At
positive integral multiples of an irrational step, its limiting distribution is uniform on
minus four to four. A reduced rational step with denominator k instead gives k equally weighted
atoms. Convergence is in distribution.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 12, §2, square example,
pp. 157–158,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=157>.
The integral-radius count is stated. The real-radius formula and both limiting laws are derived. -/
public theorem square_lattice_signed_error_distribution :
    (∀ r : ℝ, 0 ≤ r → (squareDilationPoints r).card=(2*⌊r⌋₊+1)^2) ∧
      (∀ θ : ℝ, 0 < θ → Irrational θ → ∀ a b : ℝ, -4 ≤ a → a ≤ b → b ≤ 4 →
        (by classical exact Tendsto (fun N : ℕ ↦ (((range N).filter (fun n ↦
          squareDilationError (((n+1:ℕ):ℝ)*θ) ∈ Set.Icc a b)).card:ℝ)/N) atTop (𝓝 ((b-a)/8)))) ∧
      (∀ θ : ℝ, 0 < θ → Irrational θ → ∀ y : ℝ,
        (∀ ε>0, ∀ N : ℕ, ∃ n≥N, |squareDilationError (((n+1:ℕ):ℝ)*θ)-y|<ε) ↔ y∈Set.Icc (-4) 4) ∧
      ∀ h k : ℕ, 0 < h → 0 < k → h.Coprime k → ∀ g : ℝ → ℝ, Continuous g →
        Tendsto (fun N : ℕ ↦ (∑ n∈range N,g (squareDilationError (((n+1:ℕ):ℝ)*(h/k))))/(N:ℝ)) atTop
          (𝓝 ((∑ j∈range k,g (4-8*(j:ℝ)/k))/(k:ℝ))) := by
  classical
  refine ⟨card,fun θ ht irr a b ha hab hb ↦ by
    apply (interval θ ht irr a b ha hab hb).congr; intro N; unfold freq; congr!,
    ?_,fun _ _ ↦ rationalMean⟩
  intro θ ht irr y
  let x (n : ℕ) := squareDilationError (((n+1:ℕ):ℝ)*θ)
  have decay := delta θ ht
  have bounds (n) : -4≤model (((n+1:ℕ):ℝ)*θ) ∧ model (((n+1:ℕ):ℝ)*θ)≤4 := by
    dsimp [model]
    have a := Int.fract_nonneg (((n+1:ℕ):ℝ)*θ)
    have b := Int.fract_lt_one (((n+1:ℕ):ℝ)*θ); constructor <;> linarith
  constructor
  · intro h; by_contra H; change ¬(-4≤y ∧ y≤4) at H; push Not at H
    rcases lt_or_ge y (-4) with hy|hy
    · let ε := (-4-y)/3; have ep : 0<ε := by dsimp [ε]; linarith
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp decay).1 (-ε) (by linarith))
      obtain ⟨n,hn,e⟩ := h ε ep N; rw [abs_lt] at e
      have b := (bounds n).1; have d := hN n hn; dsimp [ε] at *; linarith
    · have hy' := H hy; let ε := (y-4)/3; have ep : 0<ε := by dsimp [ε]; linarith
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp decay).2 ε ep)
      obtain ⟨n,hn,e⟩ := h ε ep N; rw [abs_lt] at e
      have b := (bounds n).2; have d := hN n hn; dsimp [ε] at *; linarith
  · rintro ⟨yl,yh⟩ ε ep N
    let a := max (-4) (y-ε/2); let b := min 4 (y+ε/2)
    have h : a<b := max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have H := interval θ ht irr a b (le_max_left ..) h.le (min_le_left ..)
    by_contra! no
    have bound : ∀ᶠ n in atTop, x n∈Set.Icc a b → False := by
      filter_upwards [eventually_ge_atTop N] with n hn ⟨l,u⟩
      have ne := no n hn; have low := (le_max_right (-4:ℝ) (y-ε/2)).trans l
      have up := u.trans (min_le_right (4:ℝ) (y+ε/2))
      exact (not_lt.mpr ne) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    obtain ⟨C,hC⟩ := freqEvent bound
    have z := (tendsto_const_nhds (x:=C)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    have bad := le_of_tendsto_of_tendsto H z
      (Eventually.of_forall fun n ↦ by simpa [freq,x] using hC n)
    linarith

end
end MetaMathlibExt
