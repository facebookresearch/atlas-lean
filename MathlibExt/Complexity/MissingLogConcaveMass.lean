/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **A discrete log-concavity gap admits precisely an interval of total masses.**
Two known log heights enclose a run of missing bins. The first slope in the run cannot
exceed $u$, and its last slope must be at least $v$, as imposed by the adjacent exterior
bins. Assume the endpoint chord has slope between these caps. Among concave log-height
sequences, the chord simultaneously minimizes all interior masses. The smaller of the
two exterior supporting lines simultaneously maximizes them. Every mass sum between
those two extreme sums is attained, even with both endpoints held fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, starts with a positive law on a finite alphabet.
The sharp hidden-mass interval under decreasing log slopes is proved here. -/
theorem missing_log_concave_mass (n : ℕ) (A B u v : ℝ) :
    let N := n+2; let slope := (B-A)/(N:ℝ)
    let L := fun i : ℕ => A+slope*i
    let U := fun i : ℕ => min (A+u*i) (B-v*((N:ℝ)-i))
    let conc := fun (f : ℕ → ℝ) => ∀ i j k : ℕ,i≤j → j≤k → k≤N →
      ((k:ℝ)-j)*f i+((j:ℝ)-i)*f k≤((k:ℝ)-i)*f j
    let ok := fun f => f 0=A ∧ f N=B ∧ f 1-f 0≤u ∧ v≤f N-f (N-1) ∧ conc f
    let mass := fun (f : ℕ → ℝ) => ∑ i∈range (N-1),exp (f (i+1))
    v≤slope → slope≤u → ok L ∧ ok U ∧ (∀ f,ok f → ∀ i≤N,L i≤f i ∧ f i≤U i) ∧
      ∀ M : ℝ,(∃ f,ok f ∧ mass f=M) ↔ M∈Icc (mass L) (mass U) := by
  intro N s L U conc ok mass low high
  have size : 2≤N := by dsimp only [N]; omega
  have np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have pre : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one]
  have scale : s*N=B-A := div_mul_cancel₀ _ np.ne'
  have L0 : L 0=A := by simp [L]
  have LN : L N=B := by dsimp only [L]; linarith only [scale]
  have U0 : U 0=A := by
    dsimp only [U]; push_cast; rw [mul_zero,add_zero,sub_zero,min_eq_left]
    nlinarith only [scale,mul_nonneg (sub_nonneg.mpr low) np.le]
  have UN : U N=B := by
    dsimp only [U]; rw [sub_self,mul_zero,sub_zero,min_eq_right]
    nlinarith only [scale,mul_nonneg (sub_nonneg.mpr high) np.le]
  have left : ok L := by
    refine ⟨L0,LN,?_,?_,?_⟩
    · simp only [L,Nat.cast_one,Nat.cast_zero,mul_zero,mul_one,add_zero]; linarith only [high]
    · dsimp only [L]; rw [pre]; linarith only [low]
    · intro i j k _ _ _; dsimp only [L]; apply le_of_eq; ring
  have right : ok U := by
    refine ⟨U0,UN,?_,?_,?_⟩
    · rw [U0]; have e : U 1≤A+u*(1:ℕ) := min_le_left _ _; push_cast at e; linarith only [e]
    · rw [UN]; have e := min_le_right (A+u*((N-1:ℕ):ℝ)) (B-v*((N:ℝ)-((N-1:ℕ):ℝ)))
      change U (N-1)≤_ at e; rw [pre] at e; linarith only [e]
    · intro i j k ij jk _; have a : 0≤(k:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast jk)
      have b : 0≤(j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast ij)
      dsimp only [U]; rcases le_total (A+u*j) (B-v*((N:ℝ)-j)) with l|l
      · rw [min_eq_left l]
        linarith only [mul_le_mul_of_nonneg_left (min_le_left (A+u*i) (B-v*((N:ℝ)-i))) a,
          mul_le_mul_of_nonneg_left (min_le_left (A+u*k) (B-v*((N:ℝ)-k))) b]
      · rw [min_eq_right l]
        linarith only [mul_le_mul_of_nonneg_left (min_le_right (A+u*i) (B-v*((N:ℝ)-i))) a,
          mul_le_mul_of_nonneg_left (min_le_right (A+u*k) (B-v*((N:ℝ)-k))) b]
  have bound f (fit : ok f) i (hi : i≤N) : L i≤f i ∧ f i≤U i := by
    obtain ⟨f0,fN,e,d,c⟩ := fit
    have chord := c 0 i N (by omega) hi le_rfl; rw [f0,fN] at chord; push_cast at chord
    constructor
    · apply le_of_mul_le_mul_left (a := (N:ℝ)) _ np; dsimp only [L]
      nlinarith only [chord,congrArg (fun z : ℝ => z*i) scale]
    · apply le_min
      · by_cases z : i=0; · subst i; rw [f0]; simp
        have g := c 0 1 i (by decide) (by omega) hi; rw [f0] at g e; push_cast at g
        have pos : 0≤(i:ℝ) := by positivity
        nlinarith only [g,mul_le_mul_of_nonneg_left e pos]
      · by_cases z : i=N; · subst i; rw [fN]; simp
        have g := c i (N-1) N (by omega) (by omega) le_rfl; rw [fN,pre] at g; rw [fN] at d
        have pos : 0≤(N:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hi)
        nlinarith only [g,mul_le_mul_of_nonneg_left d pos]
  let mix := fun t : ℝ => fun i => (1-t)*L i+t*U i
  have fit t (ht : t∈Icc (0:ℝ) 1) : ok (mix t) := by
    have ht' := sub_nonneg.mpr ht.2; dsimp only [mix]
    refine ⟨by dsimp only; rw [L0,U0]; ring,by dsimp only; rw [LN,UN]; ring,?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left left.2.2.1 ht',
        mul_le_mul_of_nonneg_left right.2.2.1 ht.1]
    · nlinarith only [mul_le_mul_of_nonneg_left left.2.2.2.1 ht',
        mul_le_mul_of_nonneg_left right.2.2.2.1 ht.1]
    · intro i j k a b h; linarith only [mul_le_mul_of_nonneg_left (left.2.2.2.2 i j k a b h) ht',
        mul_le_mul_of_nonneg_left (right.2.2.2.2 i j k a b h) ht.1]
  refine ⟨left,right,bound,fun M => ⟨?_,?_⟩⟩
  · rintro ⟨f,ok,rfl⟩; constructor <;> apply sum_le_sum <;> intro i hi
    · exact exp_le_exp.mpr (bound _ ok _ (by have := mem_range.mp hi; omega)).1
    · exact exp_le_exp.mpr (bound _ ok _ (by have := mem_range.mp hi; omega)).2
  · intro h; have cont : Continuous (fun t => mass (mix t)) := by dsimp only [mass,mix]; fun_prop
    have zero : mix 0=L := by funext i; simp [mix]
    have one : mix 1=U := by funext i; simp [mix]
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) cont.continuousOn
      (show M∈Icc (mass (mix 0)) (mass (mix 1)) by rwa [zero,one])
    exact ⟨mix t,fit t ht,e⟩

end MathlibExt.Probability
