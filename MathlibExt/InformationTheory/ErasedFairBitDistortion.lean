/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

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

/-- **Rate–distortion optimization for a fair bit observed through erasure.**
A fair source bit is observed without error with probability $1-\delta$ and is otherwise
erased, independently. The reconstruction has no side information. A stochastic binary output
rule is specified by its probabilities of reporting one at observations zero, one and erasure.
For $0\le\delta<1$ and $\delta/2\le D\le1/2$, the smallest mutual information in nats between
observation and report under mean Hamming loss at most $D$ is
$(1-\delta)(\log 2-h(t))$, where $t=(D-\delta/2)/(1-\delta)$ and $h$ is binary entropy.
An optimizer flips each visible bit with probability $t$ and reports a fair bit on erasure.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.18(b), p. 548, asks for the difference of two ternary
entropies on the displayed distortion interval. The equivalent nats formula for the finite
single-letter problem and the stated optimal rule are proved here; no operational coding
limit is asserted. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_fair_bit_distortion (δ D : ℝ) (hδ : δ ∈ Ico 0 1)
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

end InformationTheory
