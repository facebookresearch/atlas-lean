/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import MathlibExt.Analysis.Fourier.BooleanCubeFKN

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private noncomputable def kernel {n} (r : ℝ) (x y : BoolCube n) :=
  ∏ i,(1+r*cubeVal (x i)*cubeVal (y i))/2
private noncomputable def agree {n} (r : ℝ) (f g h : BoolCube n → ℝ) :=
  𝔼 x, ∑ a, ∑ b, ∑ c,kernel r x a*kernel r x b*kernel r x c*(if f a=g b ∧ g b=h c then 1 else 0)
private lemma mass {n} (r : ℝ) (x : BoolCube n) : ∑ a,kernel r x a=1 := by
  dsimp only [kernel]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (1+r*cubeVal (x i)*cubeVal b)/2)]
  apply prod_eq_one; intro i _
  rw [Fintype.sum_bool]; cases x i <;> norm_num [cubeVal] <;> ring
private lemma pairs {n} (r : ℝ) (f g h : BoolCube n → ℝ)
    (sf : ∀ x, f x = 1 ∨ f x = -1) (sg : ∀ x, g x = 1 ∨ g x = -1)
    (sh : ∀ x, h x = 1 ∨ h x = -1) :
    let dot := fun (a b : BoolCube n → ℝ) => 𝔼 x,boolNoiseOp r a x*boolNoiseOp r b x
    4*agree r f g h=1+dot f g+dot f h+dot g h := by
  intro dot
  have val a b c : (4:ℝ)*(if f a=g b ∧ g b=h c then 1 else 0)=1+f a*g b+f a*h c+g b*h c := by
    rcases sf a with x|x <;> rcases sg b with y|y <;> rcases sh c with z|z <;> norm_num [x,y,z]
  let K := kernel (n := n) r
  have eq x a b c : 4*(K x a*K x b*K x c*(if f a=g b ∧ g b=h c then 1 else 0)) =
      K x a*K x b*K x c + (K x a*f a)*(K x b*g b)*K x c +
      (K x a*f a)*K x b*(K x c*h c) + K x a*(K x b*g b)*(K x c*h c) := by
    linear_combination K x a*K x b*K x c*val a b c
  have fact (u v w : BoolCube n → ℝ) : (∑ a,∑ b,∑ c,u a*v b*w c)=(∑ a,u a)*(∑ b,v b)*(∑ c,w c) := by
    simp only [← mul_sum, ← sum_mul]
  dsimp only [agree]; rw [mul_expect]; change (𝔼 x,4*(∑ a, ∑ b, ∑ c,K x a*K x b*K x c*_)) = _
  simp_rw [mul_sum,eq,sum_add_distrib,fact]
  simp only [K,mass,one_mul,mul_one,expect_add_distrib,Fintype.expect_const]
  rfl

/-- **Optimal no-message agreement for three noisy receivers.**
Let a uniform word of $n>0$ signs be passed independently through three identical noise
channels. Each coordinate independently retains its source sign with probability
$(1+r)/2$, where $0<r<1$. Each receiver applies a possibly different sign function whose
mean on uniform words is zero. The probability that all three answers match is at most
$(1+3r^2)/4$. Choosing the same coordinate at all three receivers achieves this bound. Equality
requires that the three functions be identical and equal to one coordinate or its negative.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Proposition 2.50, p. 56, and the three-receiver conclusion of Exercise
2.56(b), p. 66. The proposition controls noise stability, and the exercise asks for the optimal
strategy for three receivers. The explicit agreement probability and its equality
characterization are proved here. -/
theorem three_receiver_agreement {n : ℕ} (i : Fin n) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    let K := fun (x y : BoolCube n) => ∏ j,(1+r*cubeVal (x j)*cubeVal (y j))/2
    let P := fun (f g h : BoolCube n → ℝ) => 𝔼 x, ∑ a,∑ b,∑ c,K x a*K x b*K x c*
      (if f a=g b ∧ g b=h c then (1:ℝ) else 0)
    let fair := fun (f : BoolCube n → ℝ) => (∀ x, f x = 1 ∨ f x = -1) ∧ (𝔼 x,f x)=0
    (∀ f g h,fair f → fair g → fair h → P f g h ≤ (1+3*r^2)/4) ∧
      fair (fun x => cubeVal (x i)) ∧ P (fun x => cubeVal (x i)) (fun x => cubeVal (x i))
        (fun x => cubeVal (x i)) = (1+3*r^2)/4 ∧
      ∀ f g h,fair f → fair g → fair h → P f g h=(1+3*r^2)/4 →
        f=g ∧ f=h ∧ ∃ j : Fin n, f=(fun x => cubeVal (x j)) ∨ f=(fun x => -cubeVal (x j)) := by
  classical
  intro K P fair
  let dot := fun (a b : BoolCube n → ℝ) => 𝔼 x,boolNoiseOp r a x*boolNoiseOp r b x
  have diag (f) (hf : fair f) : dot f f ≤ r^2 := by
    have one x : f x^2=1 := by rcases hf.1 x with h|h <;> simp [h]
    have norm : ∑ S,boolFourierCoeff n f S^2=1 := by
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; simp [one]
    dsimp only [dot]; simp_rw [← sq]
    rw [expect_sq_eq_sum_boolFourierCoeff_sq, ← mul_one (r^2), ← norm,mul_sum]
    apply sum_le_sum; intro S _; rw [boolFourierCoeff_boolNoiseOp,mul_pow]; by_cases z : S=∅
    · simp [z, ← expect_eq_boolFourierCoeff_empty,hf.2]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (pow_nonneg hr.1.le _)
      simpa using pow_le_pow_of_le_one hr.1.le hr.2.le (card_pos.mpr (nonempty_iff_ne_empty.mpr z))
  have cross (a b) (ha : fair a) (hb : fair b) : dot a b ≤ r^2 := by
    have pos := expect_nonneg (s := univ)
      (fun x _ => sq_nonneg (boolNoiseOp r a x-boolNoiseOp r b x))
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,mul_assoc, ← mul_expect] at pos
    have A := diag a ha; have B := diag b hb; dsimp only [dot] at *; simp_rw [← sq] at A B; linarith
  have unique (a b : BoolCube n → ℝ) (ha : fair a) (hb : fair b) (atMax : dot a b=r^2) :
      a=b ∧ dot a a = r^2 := by
    let gap x := (boolNoiseOp r a x-boolNoiseOp r b x)^2
    have identity : (𝔼 x,gap x) = dot a a-2*dot a b+dot b b := by
      simp only [gap,sub_sq,expect_add_distrib,expect_sub_distrib,mul_assoc, ← mul_expect,dot, ← sq]
    have gap0 := expect_nonneg (s := univ) fun x _ =>
      sq_nonneg (boolNoiseOp r a x-boolNoiseOp r b x)
    change 0 ≤ 𝔼 x,gap x at gap0
    have emp : (𝔼 x,gap x)=0 := by linarith [diag a ha,diag b hb]
    have sm : boolNoiseOp r a=boolNoiseOp r b := by
      funext x; have h := (expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ =>
        sq_nonneg (boolNoiseOp r a x-boolNoiseOp r b x))).mp emp x (mem_univ _)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    refine ⟨boolFourierCoeff_injective (funext fun S => ?_),by linarith [diag a ha,diag b hb]⟩
    have H := congrArg (fun f => boolFourierCoeff n f S) sm
    simp only [boolFourierCoeff_boolNoiseOp] at H
    exact mul_left_cancel₀ (pow_ne_zero _ hr.1.ne') H
  have singleton (a : BoolCube n → ℝ) (fa : fair a) (att : dot a a=r^2) :
      ∃ j : Fin n, a=(fun x => cubeVal (x j)) ∨ a=(fun x => -cubeVal (x j)) := by
    let w S := boolFourierCoeff n a S^2
    have mass : ∑ S,w S=1 := by
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have one x : a x^2=1 := by
        rcases fa.1 x with h|h <;> simp [h]
      simp [one]
    have em : w ∅=0 := by simp [w, ← expect_eq_boolFourierCoeff_empty,fa.2]
    have energy : (∑ S,(r^S.card)^2 * w S)=r^2 := by
      dsimp only [dot] at att; simp_rw [← sq] at att
      rw [expect_sq_eq_sum_boolFourierCoeff_sq] at att
      simpa only [boolFourierCoeff_boolNoiseOp,mul_pow,w] using att
    let cost (S : Finset (Fin n)) := (r^2-(r^S.card)^2)*w S
    have zero : ∑ S,cost S=0 := by
      simp only [cost,sub_mul,sum_sub_distrib, ← mul_sum,mass,mul_one,energy,sub_self]
    have nn S : 0≤cost S := by
      by_cases e : S=∅
      · simp [cost,e,em]
      · have p : r^S.card ≤ r := by
          simpa using pow_le_pow_of_le_one hr.1.le hr.2.le
            (card_pos.mpr (nonempty_iff_ne_empty.mpr e))
        exact mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (pow_nonneg hr.1.le _) p 2)) (sq_nonneg _)
    have tail S (notone : S.card ≠ 1) : w S=0 := by
      by_cases e : S=∅
      · simpa [e] using em
      have card := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      have p : r^S.card < r := by
        simpa using pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 (show 1<S.card by omega)
      have cp : 0 < r^2-(r^S.card)^2 := by
        nlinarith [mul_pos (sub_pos.mpr p) (add_pos hr.1 (pow_pos hr.1 S.card))]
      have vanish := (sum_eq_zero_iff_of_nonneg (fun s _ => nn s)).mp zero S (mem_univ _)
      exact (mul_eq_zero.mp vanish).resolve_left cp.ne'
    have W : ∑ S : Finset (Fin n) with S.card=1,w S=1 := by
      rw [← mass]; exact sum_subset (filter_subset ..) fun S _ out => tail S (by simpa using out)
    obtain ⟨C,hC⟩ := fkn_theorem
    obtain ⟨j,ev⟩ := hC n (Nat.zero_lt_of_lt i.isLt) a fa.1 0 (by simpa [w] using W.ge)
    have equal (b : BoolCube n → ℝ) (lo : boolDist a b≤C*0) : a=b := by
      have z : boolDist a b = 0 := le_antisymm (by simpa using lo)
        (expect_nonneg fun _ _ => by split <;> norm_num)
      funext x
      have h := (expect_eq_zero_iff_of_nonneg (s := univ)
        (f := fun x => if a x ≠ b x then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num)).mp z x (mem_univ _)
      by_contra ne; simp [ne] at h
    exact ⟨j,ev.imp (equal _) (equal _)⟩
  constructor
  · intro f g h hf hg hh; have H := pairs r f g h hf.1 hg.1 hh.1
    change 4*(P f g h)=1+dot f g+dot f h+dot g h at H
    linarith [cross f g hf hg,cross f h hf hh,cross g h hg hh]
  let f := fun x : BoolCube n => cubeVal (x i)
  have eq : f=cubeChi n {i} := by funext x; simp [f,cubeChi]
  have sign x : f x=1 ∨ f x= -1 := by cases e : x i <;> simp [f,e,cubeVal]
  have zero : (𝔼 x,f x)=0 := by rw [eq,expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]; simp
  have d : dot f f=r^2 := by
    dsimp only [dot]; rw [eq]; simp [boolNoiseOp_cubeChi,mul_mul_mul_comm,sq]
  have H := pairs r f f f sign sign sign; change 4*(P f f f)=1+dot f f+dot f f+dot f f at H
  refine ⟨⟨sign,zero⟩,by change P f f f=_; linarith,?_⟩
  intro a b c ha hb hc top; have G := pairs r a b c ha.1 hb.1 hc.1
  change 4*(P a b c)=1+dot a b+dot a c+dot b c at G
  have ab := cross a b ha hb; have ac := cross a c ha hc; have bc := cross b c hb hc
  obtain ⟨same,diagEq⟩ := unique a b ha hb (by linarith)
  exact ⟨same,(unique a c ha hc (by linarith)).1,singleton a ha diagEq⟩

end BooleanCube
