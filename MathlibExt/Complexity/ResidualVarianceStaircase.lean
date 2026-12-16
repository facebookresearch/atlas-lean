/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- Residual mean and variance after adjoining successive earlier sites at equal spacing.
At extension `k`, probability `s k` continues into the preceding tail; otherwise stop here. -/
def tailGridMoments (H : ℝ) (s : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | k+1 => let (m,v) := tailGridMoments H s k
           (s k*(H+m),s k*v+s k*(1-s k)*(H+m)^2)

private theorem twoTailBranches (k A : ℝ) (pk : 0 ≤ k) (big : 4 * (k + 1) < A) :
    let f := fun x : ℝ => x*k+x*(1-x)*A
    ∀ b : Bool,∃! x : ℝ,(if b then x∈Ioo (1/2:ℝ) 1 else x∈Ioo (0:ℝ) (1/2)) ∧ f x=k+1 := by
  intro f; have pos : 0<A := by linarith
  have half : k+1<f (1/2) := by dsimp only [f]; linarith only [big,pk]
  have z : f 0<k+1 := by dsimp only [f]; linarith only [pk]
  have o : f 1<k+1 := by dsimp only [f]; linarith only [pk]
  have ct : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨l,bl,el⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2) ct.continuousOn
    ⟨z.le,half.le⟩
  obtain ⟨r,br,er⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ)≤1) ct.continuousOn
    ⟨o.le,half.le⟩
  have ll := bl.1.lt_of_ne (by rintro rfl; linarith only [el,z])
  have lu := bl.2.lt_of_ne (by rintro rfl; linarith only [el,half])
  have rl := br.1.lt_of_ne (by rintro rfl; linarith only [er,half])
  have ru := br.2.lt_of_ne (by rintro rfl; linarith only [er,o])
  have sum : A*(l+r)=k+A := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (lu.trans rl).ne); dsimp only [f] at el er
    linear_combination er-el
  have pair x (v : f x=k+1) : x=l ∨ x=r := by
    have p : (x-l)*(x-r)=0 := by
      apply mul_left_cancel₀ pos.ne'; dsimp only [f] at v el
      linear_combination el-v-(x-l)*sum
    simpa [mul_eq_zero,sub_eq_zero] using p
  intro b; cases b
  · refine ⟨l,⟨⟨ll,lu⟩,el⟩,fun x hx => (pair x hx.2).resolve_right ?_⟩
    exact (lt_trans (show x<1/2 from hx.1.2) rl).ne
  · refine ⟨r,⟨⟨rl,ru⟩,er⟩,fun x hx => (pair x hx.2).resolve_left ?_⟩
    exact (lt_trans lu (show 1/2<x from hx.1.1)).ne'

/-- **One independent branch per gap for a staircase of residual lifetime variances.**
Use $n+1$ equally spaced lifetime sites, with spacing $H>0$ and $H^2>4n$. Starting
at the last site, specify the conditional residual variances to be $0,1,\ldots,n$
as each earlier site is added. There is exactly one continuation vector for each
choice of below-half or above-half continuation in each of the $n$ gaps. These exhaust
all interior fits: a continuation of exactly one half overshoots the required variance.
The vector is padded by zeros after its final gap.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law.
Exponential ambiguity of conditional residual variances on a separated lifetime grid is proved
here. -/
theorem residual_variance_staircase (n : ℕ) (H : ℝ) (ph : 0 < H) (space : 4 * (n : ℝ) < H ^ 2) :
    let B := fun (b : Bool) (x : ℝ) => if b then x∈Ioo (1/2:ℝ) 1 else x∈Ioo (0:ℝ) (1/2)
    let fit := fun s : ℕ → ℝ => (∀ k<n,s k∈Ioo (0:ℝ) 1 ∧ (tailGridMoments H s (k+1)).2=(k:ℝ)+1) ∧
      ∀ k≥n,s k=0
    (∀ b : ℕ → Bool,∃! s,fit s ∧ ∀ k<n,B (b k) (s k)) ∧
      ∀ s,fit s → ∀ k<n,s k≠1/2 := by
  classical
  intro B fit
  have bound k (hk : k<n) (m : ℝ) (pm : 0≤m) : 4*((k:ℝ)+1)<(H+m)^2 := by
    have v : (k:ℝ)+1≤n := by exact_mod_cast (show k+1≤n by omega)
    nlinarith only [v,space,mul_nonneg ph.le pm,sq_nonneg m]
  have nonneg s (h : ∀ i<n,0≤s i) k (hk : k≤n) : 0≤(tailGridMoments H s k).1 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact mul_nonneg (h k (by omega)) (add_nonneg ph.le (ih (by omega)))
  have interior b x (h : B b x) : x∈Ioo (0:ℝ) 1 := by
    cases b <;> simp only [B,Bool.false_eq_true,ite_false,ite_true,mem_Ioo] at h <;>
      constructor <;> linarith only [h.1,h.2]
  have prev s (h : fit s) k (hk : k≤n) : (tailGridMoments H s k).2=(k:ℝ) := by
    cases k with
    | zero => simp [tailGridMoments]
    | succ k => simpa only [Nat.cast_succ] using (h.1 k (by omega)).2
  constructor
  · intro b
    let pred := fun k (m x : ℝ) => B (b k) x ∧ x*(k:ℝ)+x*(1-x)*(H+m)^2=(k:ℝ)+1
    let pick := fun k m => Classical.epsilon (pred k m)
    have u k (hk : k<n) m (pm : 0≤m) : ∃! x,pred k m x :=
      twoTailBranches k ((H+m)^2) (Nat.cast_nonneg _) (bound k hk m pm) (b k)
    have chosen k hk m pm : pred k m (pick k m) := Classical.epsilon_spec (u k hk m pm).exists
    let M := Nat.rec (motive := fun _ => ℝ) 0 (fun k m => pick k m*(H+m))
    have posM k (hk : k≤n) : 0≤M k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        exact mul_nonneg (interior _ _ (chosen k (by omega) _ (ih (by omega))).1).1.le
          (add_nonneg ph.le (ih (by omega)))
    let s := fun k => if k<n then pick k (M k) else 0
    have spec k (hk : k<n) : pred k (M k) (s k) := by
      simpa [s,hk] using chosen k hk _ (posM k hk.le)
    have ms k (hk : k≤n) : (tailGridMoments H s k).1=M k ∧ (tailGridMoments H s k).2=(k:ℝ) := by
      induction k with
      | zero => exact ⟨rfl,by simp [tailGridMoments]⟩
      | succ k ih =>
        have h : k<n := by omega
        obtain ⟨m,v⟩ := ih h.le; simp only [tailGridMoments,m,v,Nat.cast_succ]
        exact ⟨by simp [s,M,h],(spec k h).2⟩
    refine ⟨s,⟨⟨fun k hk => ⟨interior _ _ (spec k hk).1,by simpa using (ms (k+1) (by omega)).2⟩,
      fun k hk => ite_eq_right (Nat.not_lt.mpr hk)⟩,fun k hk => (spec k hk).1⟩,?_⟩
    rintro z ⟨fz,bz⟩
    have step k (hk : k<n) (eq : (tailGridMoments H z k).1=M k) : z k=s k := by
      have e := (fz.1 k hk).2; simp only [tailGridMoments,eq,prev z fz k hk.le] at e
      exact (u k hk _ (posM k hk.le)).unique ⟨bz k hk,e⟩ (spec k hk)
    have mz k (hk : k≤n) : (tailGridMoments H z k).1=M k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h : k<n := by omega
        have eq := ih h.le; change z k*(H+(tailGridMoments H z k).1)=_
        rw [step k h eq,eq]; simp [M,s,h]
    funext k; by_cases h : k<n; · exact step k h (mz k h.le)
    rw [fz.2 k (by omega)]; simp [s,h]
  · intro s h k hk eq; have pm := nonneg s (fun i hi => (h.1 i hi).1.1.le) k hk.le
    have big := bound k hk _ pm; have val := (h.1 k hk).2
    simp only [tailGridMoments,prev s h k hk.le,eq] at val
    linarith only [big,val,Nat.cast_nonneg (α := ℝ) k]

end MathlibExt.Probability
