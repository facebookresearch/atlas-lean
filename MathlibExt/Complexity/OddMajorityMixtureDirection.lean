/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open ProbabilityTheory Finset Filter
open scoped BigOperators Topology

/-- **Eventual direction of majority accuracy under an unobserved mixture of vote biases.**
A finite probability law selects an interior bias once per panel; all votes are then
independent with that bias. Let $A_m$ be the probability of a positive majority among
$2m+1$ votes. Group the biases by $u=p(1-p)$ and, within a group, average $2p-1$ with
the original masses (without renormalizing). If all group sums vanish, every increment
is zero. Otherwise the group with largest surviving $u$ determines the eventual sign
of $A_{m+1}-A_m$, and the normalized increments converge to its signed mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, specifies odd majority. The eventual direction
and the cancellation criterion for a finite mixture of vote biases are proved here. -/
theorem odd_majority_mixture_direction {I : Type*} [Fintype I] (p w : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (hw : ∀ i, 0 ≤ w i) (mass : (∑ i, w i) = 1) :
    let A := fun m => ∑ i,w i*binomTail (2*m+1) (m+1) (p i)
    let u := fun i => p i*(1-p i)
    let B := univ.image u
    let c := fun b : ℝ => ∑ i with u i=b,w i*(2*p i-1)
    let Δ := fun m => A (m+1)-A m
    let K := fun m : ℕ => ((2*m+1).choose m : ℝ)
    A 0∈Set.Icc (0:ℝ) 1 ∧ (∀ m,Δ m=K m*∑ b∈B,c b*b^(m+1)) ∧
      ((∀ b∈B,c b=0) → ∀ m,Δ m=0) ∧
      ∀ b∈B,c b≠0 → (∀ t∈B,c t≠0 → t≤b) →
        Tendsto (fun m => Δ m/(K m*b^(m+1))) atTop (𝓝 (c b)) ∧
        ∀ᶠ m in atTop,0<Δ m*c b := by
  classical
  intro A u B c Δ K
  have single (x : ℝ) (m : ℕ) : binomTail (2*(m+1)+1) (m+1+1) x-binomTail (2*m+1) (m+1) x=
      K m*(2*x-1)*(x*(1-x))^(m+1) := by
    let N := 2*m+1
    have symm : N.choose (m+1)=N.choose m := by
      rw [←show N-m=m+1 by dsimp only [N]; omega,Nat.choose_symm (by dsimp only [N]; omega)]
    have h₁ := binomTail_succ_trials (N+1) (m+1) x
    have h₂ := binomTail_succ_trials N (m+1) x
    have h₃ := binomTail_eq_mass_add_of_le (n := N) (k := m+1) (by dsimp [N]; omega) x
    rw [h₂,Nat.choose_succ_succ N m,symm] at h₁
    rw [symm] at h₃
    have a : N-(m+1)=m := by dsimp [N]; omega
    have b : N+1-(m+1)=m+1 := by dsimp [N]; omega
    rw [a,b] at h₁; rw [a] at h₃; push_cast at h₁
    change binomTail (N+1+1) (m+1+1) x-binomTail N (m+1) x=_
    rw [h₁,h₃]; change _=(N.choose m:ℝ)*(2*x-1)*(x*(1-x))^(m+1)
    rw [mul_pow]; simp only [pow_succ]; ring
  have exactΔ m : Δ m=K m*∑ b∈B,c b*b^(m+1) := by
    dsimp only [Δ,A]; rw [←sum_sub_distrib,mul_sum]; dsimp only [c]
    simp_rw [sum_mul,mul_sum]
    rw [sum_congr rfl (fun i _ => (mul_sub (w i) _ _).symm)]; simp_rw [single]
    rw [←sum_fiberwise_of_maps_to (t := B) (fun i _ => mem_image_of_mem u (mem_univ i))
      (fun i => w i*(K m*(2*p i-1)*(p i*(1-p i))^(m+1)))]
    apply sum_congr rfl; intro b _; apply sum_congr rfl; intro i hi
    have eq := (mem_filter.mp hi).2; change u i=b at eq
    change w i*(K m*(2*p i-1)*u i^(m+1))=_; rw [eq]; ring
  have kp m : 0<K m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have bp b (hb : b∈B) : 0<b := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb; exact mul_pos (hp i).1 (sub_pos.mpr (hp i).2)
  have init : A 0=∑ i,w i*p i := by simp [A,binomTail]
  refine ⟨by rw [init]; exact ⟨sum_nonneg (fun i _ => mul_nonneg (hw i) (hp i).1.le),
    (sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (hp i).2.le)).trans_eq mass⟩,exactΔ,?_,?_⟩
  · intro zero m; rw [exactΔ,sum_eq_zero (fun b hb => by rw [zero b hb,zero_mul]),mul_zero]
  · intro b hb nz last; have pb := bp b hb
    let v := fun (t : ℝ) m => c t*(t/b)^(m+1)
    have normalize m : Δ m/(K m*b^(m+1))=∑ t∈B,v t m := by
      rw [exactΔ,mul_div_mul_left _ _ (kp m).ne',sum_div]; apply sum_congr rfl
      intro t _; simp [v,div_pow,mul_div_assoc]
    have term t (ht : t∈B) : Tendsto (v t) atTop (𝓝 (if t=b then c b else 0)) := by
      by_cases eq : t=b
      · subst t; simp [v,pb.ne']
      · rw [ite_eq_right eq]; by_cases z : c t=0
        · simp [v,z]
        · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (bp _ ht).le pb.le)
            ((div_lt_one pb).mpr ((last _ ht z).lt_of_ne eq))
          simpa [v,pow_succ] using (tendsto_const_nhds (x := c t)).mul (h.mul_const (t/b))
    have lim : Tendsto (fun m => Δ m/(K m*b^(m+1))) atTop (𝓝 (c b)) := by
      simp_rw [normalize]; simpa [hb] using tendsto_finsetSum B term
    refine ⟨lim,?_⟩
    have h := (lim.mul_const (c b)).eventually (lt_mem_nhds (mul_self_pos.mpr nz))
    filter_upwards [h] with m hm
    change 0<Δ m/(K m*b^(m+1))*c b at hm
    rw [div_mul_eq_mul_div] at hm
    exact (div_pos_iff_of_pos_right (mul_pos (kp m) (pow_pos pb _))).mp hm

end MathlibExt.Probability
