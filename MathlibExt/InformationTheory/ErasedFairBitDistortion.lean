/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import MathlibExt.InformationTheory.FiniteRateDistortion

namespace InformationTheory

open Real Set

private lemma binarySplit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a+negMulLog b=negMulLog (a+b)+(a+b)*binEntropy (a/(a+b)) := by
  by_cases z : a+b=0
  · have x : a=0 := by linarith
    have y : b=0 := by linarith
    simp [x,y]
  let t := a/(a+b)
  have x : (a+b)*t=a := by dsimp [t];field_simp
  have y : (a+b)*(1-t)=b := by rw [mul_sub,mul_one,x];ring
  have h := negMulLog_mul (a+b) t;have g := negMulLog_mul (a+b) (1-t)
  rw [x] at h;rw [y] at g;rw [h,g,binEntropy_eq_negMulLog_add_negMulLog_one_sub];dsimp [t];ring

private lemma binaryInfo (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    log 2-binEntropy ((a+1-b)/2) ≤ binEntropy ((a+b)/2)-(binEntropy a+binEntropy b)/2 := by
  let A := (1-a)/2;let B := a/2;let C := (1-b)/2;let D := b/2
  let z := B+D
  have a0 : 0≤A := by dsimp [A];linarith [ha.2]
  have b0 : 0≤B := by dsimp [B];linarith [ha.1]
  have c0 : 0≤C := by dsimp [C];linarith [hb.2]
  have d0 : 0≤D := by dsimp [D];linarith [hb.1]
  have hsum : A+C+B+D=1 := by dsimp [A,B,C,D];ring
  have z0 : 0≤z := add_nonneg b0 d0
  have z1 : 0≤1-z := by dsimp [z];linarith
  have col : A+C=1-z := by dsimp [z];linarith
  have split₁ := binarySplit B D b0 d0;have split₀ := binarySplit C A c0 a0
  rw [add_comm C A,col] at split₀
  have piece (x m : ℝ) (hx : 0≤x) (le : x≤m) : x/m ∈ Icc 0 1 ∧ m*(x/m)=x := by
    rcases (hx.trans le).eq_or_lt with z|z
    · have xx : x=0 := by linarith
      simp [← z,xx]
    · refine ⟨⟨div_nonneg hx z.le,(div_le_one z).mpr le⟩,?_⟩;field_simp
  have bz := piece B z b0 (by dsimp [z];linarith)
  have cz := piece C (1-z) c0 (by linarith)
  have J := strictConcave_binEntropy.concaveOn.2 bz.1 cz.1 z0 z1 (by ring : z+(1-z)=1)
  simp only [smul_eq_mul,bz.2,cz.2] at J
  have hEn := binEntropy_eq_negMulLog_add_negMulLog_one_sub z
  have row (v : ℝ) : negMulLog (v/2)+negMulLog ((1-v)/2)= (log 2+binEntropy v)/2 := by
    rw [show v/2=(1/2)*v by ring,show (1-v)/2=(1/2)*(1-v) by ring,
      negMulLog_mul,negMulLog_mul,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have half : negMulLog (1/2)=log 2/2 := by simp only [negMulLog_def,one_div,log_inv];ring
    rw [half];ring
  have s₁ : negMulLog B+negMulLog A=(log 2+binEntropy a)/2 := row a
  have s₂ : negMulLog D+negMulLog C=(log 2+binEntropy b)/2 := row b
  have e : B+C=(a+1-b)/2 := by dsimp [B,C];ring
  have f : z=(a+b)/2 := by dsimp [z,B,D];ring
  change negMulLog B+negMulLog D=negMulLog z+z*binEntropy (B/z) at split₁
  rw [← e,← f];linarith

-- Closed-form computation step: `loss a b` and `info a b e` are the distortion and the mutual
-- information in nats of the binary rule reporting one with probabilities `a`, `b`, `e` at
-- observations zero, one and erasure (proved for the standard definitions below).
private theorem closedForm (δ D : ℝ) (hδ : δ ∈ Ico 0 1)
    (hD : D ∈ Icc (δ / 2) (1 / 2)) :
    let r := 1-δ
    let t := (D-δ/2)/r
    let loss := fun a b : ℝ => δ/2+r*((a+1-b)/2)
    let info := fun a b e : ℝ => binEntropy (r*((a+b)/2)+δ*e)-
      r*((binEntropy a+binEntropy b)/2)-δ*binEntropy e
    let rates := {R : ℝ | ∃ a ∈ Icc 0 1, ∃ b ∈ Icc 0 1, ∃ e ∈ Icc 0 1,
      loss a b ≤ D ∧ R=info a b e}
    loss t (1-t)=D ∧ info t (1-t) (1/2)=r*(log 2-binEntropy t) ∧
      IsLeast rates (r*(log 2-binEntropy t)) := by
  intro r t loss info rates
  have rp : 0<r := sub_pos.mpr hδ.2
  have eq : r*t=D-δ/2 := by dsimp only [t];field_simp
  have tt : t ∈ Icc 0 (1/2) := ⟨div_nonneg (sub_nonneg.mpr hD.1) rp.le,
    (div_le_iff₀ rp).mpr (by dsimp [r];linarith [hD.2])⟩
  have L : loss t (1-t)=D := by dsimp [loss];nlinarith
  have I : info t (1-t) (1/2)=r*(log 2-binEntropy t) := by
    have y : r*((t+(1-t))/2)+δ*(1/2)=2⁻¹ := by dsimp [r];ring
    dsimp only [info];rw [y,binEntropy_two_inv,binEntropy_one_sub,one_div,binEntropy_two_inv]
    dsimp [r];ring
  refine ⟨L,I,⟨⟨t,⟨tt.1,by linarith [tt.2]⟩,1-t,⟨by linarith [tt.2],by linarith [tt.1]⟩,
    1/2,by constructor <;> norm_num,L.le,I.symm⟩,?_⟩⟩
  rintro R ⟨a,ha,b,hb,e,he,bd,rfl⟩
  let z := (a+b)/2
  let u := (a+1-b)/2
  have uu : 0≤u := by dsimp [u];linarith [ha.1,hb.2]
  have le : u≤t := by apply le_of_mul_le_mul_left (a := r) _ rp;change δ/2+r*u≤D at bd;linarith
  have zz : z ∈ Icc 0 1 := ⟨by dsimp [z];linarith [ha.1,hb.1],by dsimp [z];linarith [ha.2,hb.2]⟩
  have J := strictConcave_binEntropy.concaveOn.2 zz he rp.le hδ.1 (by dsimp [r];ring : r+δ=1)
  simp only [smul_eq_mul] at J
  have mono := binEntropy_strictMonoOn.monotoneOn
    (show u∈Icc 0 2⁻¹ from ⟨uu,by simpa [one_div] using le.trans tt.2⟩)
    (by simpa [one_div] using tt) le
  have v := (sub_le_sub_left mono (log 2)).trans (binaryInfo a b ha hb)
  dsimp only [info];change _ ≤ binEntropy (r*z+δ*e)-_-_
  nlinarith [mul_le_mul_of_nonneg_left v rp.le]

open scoped NNReal ENNReal

/-- **Observation of a fair bit through an erasure channel.** For $0 \le \delta \le 1$, the law on
`Option Bool` giving mass $\delta$ to `none` (an erasure) and mass $(1-\delta)/2$ to each of
`some false` and `some true`. -/
@[expose] public noncomputable def erasedFairBitLaw (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    PMF (Option Bool) :=
  PMF.ofFintype (fun y => y.elim (ENNReal.ofReal δ) fun _ => ENNReal.ofReal ((1 - δ) / 2)) (by
    have h1 : (0 : ℝ) ≤ (1 - δ) / 2 := by linarith [hδ.2]
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Fintype.sum_bool]
    rw [← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_add hδ.1 (by linarith)]
    norm_num)

/-- **Surrogate Hamming distortion for an erased bit.** The distortion between an observation in
`Option Bool` and a reconstruction in `Bool`: on an observed bit `some y` it is $0$ if the
reconstruction equals $y$ and $1$ otherwise; on the erasure `none` it is $1/2$. -/
@[expose] public noncomputable def erasureSurrogateDistortion : Option Bool → Bool → ℝ≥0
  | none, _ => 1 / 2
  | some y, x => if y = x then 0 else 1

private noncomputable def joint (p : PMF (Option Bool)) (W : Option Bool → PMF Bool) :
    PMF (Option Bool × Bool) := p.bind fun y => (W y).map (Prod.mk y)

private theorem joint_apply (p : PMF (Option Bool)) (W : Option Bool → PMF Bool)
    (y : Option Bool) (x : Bool) : joint p W (y, x) = p y * W y x := by
  classical
  rw [joint, PMF.bind_apply, tsum_eq_single y]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

private theorem joint_fst (p : PMF (Option Bool)) (W : Option Bool → PMF Bool) :
    (joint p W).map Prod.fst = p := by
  rw [joint, PMF.map_bind]
  calc
    (p.bind fun x => ((W x).map (Prod.mk x)).map Prod.fst) = p.bind PMF.pure := by
      congr 1
      funext x
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    _ = p := PMF.bind_pure _

private theorem joint_snd_apply (p : PMF (Option Bool)) (W : Option Bool → PMF Bool) (x : Bool) :
    (joint p W).map Prod.snd x = ∑ y, p y * W y x := by
  rw [joint, PMF.map_bind]
  have h (y : Option Bool) : ((W y).map (Prod.mk y)).map Prod.snd = W y := by
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp only [h, PMF.bind_apply, tsum_fintype]

private theorem toReal_false (q : PMF Bool) : (q false).toReal = 1 - (q true).toReal := by
  have h : q true + q false = 1 := by simpa [tsum_fintype, Fintype.sum_bool] using q.tsum_coe
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _), ENNReal.toReal_one] at h2
  linarith

private theorem entropy_bool (q : PMF Bool) :
    shannonEntropy q = binEntropy (q true).toReal / log 2 := by
  unfold shannonEntropy
  rw [Fintype.sum_bool, toReal_false, binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private theorem toReal_mem (q : PMF Bool) (x : Bool) : (q x).toReal ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    have := q.coe_le_one x
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩

private noncomputable def ber (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun x => ENNReal.ofReal (if x then u else 1 - u)) (by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hu.1 (by linarith [hu.2])]
    norm_num)

private theorem ber_true (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (ber u hu true).toReal = u := by
  simp [ber, PMF.ofFintype_apply, ENNReal.toReal_ofReal hu.1]

/-- **Rate–distortion function of a fair bit observed through erasure.** Let $0\le\delta<1$ and
$\delta/2\le D\le1/2$, and put $t=(D-\delta/2)/(1-\delta)$. Take the observation law on
`Option Bool` with mass $\delta$ on the erasure and $(1-\delta)/2$ on each observed bit, and the
surrogate distortion that is the Hamming distortion on an observed bit and $1/2$ on an erasure
(the conditional probability, given the observation, that a reconstruction differs from the fair
source bit; the reduction of the remote problem to this distortion is not formalized here). The
infimum, over all channels from observations to binary reconstructions with expected distortion
at most $D$, of the mutual information in bits between observation and reconstruction equals
$(1-\delta)(\log 2-h(t))/\log 2$, where $h$ is the binary entropy in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.18(b), p. 548, asks for the difference of two ternary
entropies on this distortion interval. The value of the finite single-letter problem in this
closed form is proved here; no operational coding limit is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_fair_bit_distortion (δ D : ℝ) (hδ : δ ∈ Ico 0 1)
    (hD : D ∈ Icc (δ / 2) (1 / 2)) :
    finiteRateDistortion (erasedFairBitLaw δ (Ico_subset_Icc_self hδ)) erasureSurrogateDistortion
      D = ENNReal.ofReal ((1 - δ) * (log 2 - binEntropy ((D - δ / 2) / (1 - δ))) / log 2) := by
  set p := erasedFairBitLaw δ (Ico_subset_Icc_self hδ)
  have hr : (0 : ℝ) ≤ (1 - δ) / 2 := by linarith [hδ.2]
  have pn : (p none).toReal = δ := by
    simp [p, erasedFairBitLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal hδ.1]
  have ps (y : Bool) : (p (some y)).toReal = (1 - δ) / 2 := by
    simp [p, erasedFairBitLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal hr]
  have l2 : 0 < log 2 := log_pos one_lt_two
  -- distortion and information of an arbitrary channel
  have key (W : Option Bool → PMF Bool) :
      let a := (W (some false) true).toReal
      let b := (W (some true) true).toReal
      let e := (W none true).toReal
      distortionMean erasureSurrogateDistortion (joint p W) = δ/2+(1-δ)*((a+1-b)/2) ∧
      finiteMutualInformation (joint p W) * log 2 = binEntropy ((1-δ)*((a+b)/2)+δ*e)-
        (1-δ)*((binEntropy a+binEntropy b)/2)-δ*binEntropy e := by
    intro a b e
    constructor
    · unfold distortionMean
      simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, joint_apply,
        ENNReal.toReal_mul, pn, ps, erasureSurrogateDistortion, toReal_false]
      norm_num
      ring
    · have snd : ((joint p W).map Prod.snd true).toReal = (1-δ)*((a+b)/2)+δ*e := by
        rw [joint_snd_apply, ENNReal.toReal_sum (fun y _ => ENNReal.mul_ne_top (p.apply_ne_top _)
          (PMF.apply_ne_top _ _))]
        simp only [Fintype.sum_option, Fintype.sum_bool, ENNReal.toReal_mul, pn, ps]
        ring
      rw [finiteMutualInformation_eq, joint_fst, entropy_bool, snd]
      simp only [shannonEntropy, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
        joint_apply, ENNReal.toReal_mul, pn, ps, toReal_false, Real.negMulLog_mul,
        binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      field_simp
      ring
  have hc := closedForm δ D hδ hD
  simp only at hc
  obtain ⟨_, I, _, lower⟩ := hc
  have rp : 0 < 1 - δ := sub_pos.mpr hδ.2
  set t := (D - δ / 2) / (1 - δ) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith [hD.1]) rp.le
  have t1 : t ≤ 1 / 2 := (div_le_iff₀ rp).mpr (by linarith [hD.2])
  have eq : (1 - δ) * t = D - δ / 2 := by rw [ht]; field_simp
  let W : Option Bool → PMF Bool := fun y => y.elim (ber (1 / 2) ⟨by norm_num, by norm_num⟩)
    fun z => if z then ber (1 - t) ⟨by linarith, by linarith⟩ else ber t ⟨t0, by linarith⟩
  apply le_antisymm
  · obtain ⟨k1, k2⟩ := key W
    simp only [W, Option.elim_none, Option.elim_some, ite_true, Bool.false_eq_true, ite_false,
      ber_true] at k1 k2
    refine iInf_le_of_le W (iInf_le_of_le ?_ (le_of_eq ?_))
    · change distortionMean _ (joint p W) ≤ D
      rw [k1]; nlinarith
    · change ENNReal.ofReal (finiteMutualInformation (joint p W)) = _
      congr 1
      rw [eq_div_iff l2.ne', k2, I]
  · refine le_iInf fun V => le_iInf fun hV => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨k1, k2⟩ := key V
    change distortionMean _ (joint p V) ≤ D at hV
    rw [k1] at hV
    change (1 - δ) * (log 2 - binEntropy t) / log 2 ≤ finiteMutualInformation (joint p V)
    rw [div_le_iff₀ l2, k2]
    exact lower ⟨_, toReal_mem _ _, _, toReal_mem _ _, _, toReal_mem _ _, hV, rfl⟩

end InformationTheory
