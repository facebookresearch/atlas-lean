/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Nested-barrier observations identify both the drift and the clock of a walk.**
A nearest-neighbour walk starts at site $1$ between barriers $0$ and $n+1$. At each
interior site the right-step probability is strictly between zero and one, and the mean
step duration is positive. Record at that one starting site the upper-exit probability
and the mean exit time as the upper barrier varies. Write $s_{n+1}$ for the reciprocal
probability and $b_{n+1}$ for the mean time divided by the probability; take $s_0=b_0=0$.
Given $s_1=1$, $b_1=0$ and strictly increasing scale $s$, the data are realizable exactly
when consecutive slopes of $b$ against $s$ strictly increase. First-step equations then
identify every local transition probability and mean clock uniquely.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.22, p. 374, asks for the mean duration of a fair walk to
either of two barriers. The drift and clock identification from nested observations is proved
here. -/
theorem nested_barrier_drift_clock_inverse (s b : ℕ → ℝ) (s0 : s 0 = 0) (s1 : s 1 = 1)
    (b0 : b 0 = 0) (b1 : b 1 = 0) (inc : StrictMono s) :
    let D := fun j => s (j+1)-s j
    let P := fun j => D j/(D j+D (j+1))
    let slope := fun j => (b (j+1)-b j)/D j
    let C := fun j => P j*(b (j+2)-b (j+1))-(1-P j)*(b (j+1)-b j)
    let obs := fun (p c : ℕ → ℝ) => ∀ n, ∃ h u : ℕ → ℝ,
      h 0=0 ∧ h (n+1)=1 ∧ h 1=1/s (n+1) ∧ u 0=0 ∧ u (n+1)=0 ∧ u 1=b (n+1)/s (n+1) ∧
      ∀ j<n, h (j+1)=(1-p j)*h j+p j*h (j+2) ∧ u (j+1)=c j+(1-p j)*u j+p j*u (j+2)
    (∀ p c, obs p c ↔ p=P ∧ c=C) ∧
      ((∃ p c,(∀ j,p j∈Set.Ioo (0:ℝ) 1 ∧ 0<c j) ∧ obs p c) ↔ StrictMono slope) := by
  intro D P slope C obs
  have pd j : 0<D j := sub_pos.mpr (inc (Nat.lt_succ_self _))
  have ps j : 0<s (j+1) := s0 ▸ inc (Nat.zero_lt_succ j)
  have pp j : P j∈Set.Ioo (0:ℝ) 1 := ⟨div_pos (pd _) (add_pos (pd _) (pd _)),
    (div_lt_one (add_pos (pd _) (pd _))).mpr (lt_add_of_pos_right _ (pd _))⟩
  have harmonic j : s (j+1)=(1-P j)*s j+P j*s (j+2) := by
    have h := div_mul_cancel₀ (D j) (add_pos (pd j) (pd (j+1))).ne'
    change P j*(D j+D (j+1))=D j at h; dsimp only [D] at h; linarith only [h]
  have cost j : C j=(1-P j)*b j+P j*b (j+2)-b (j+1) := by dsimp only [C]; ring
  have realizes : obs P C := by
    intro n; let t := s (n+1); let m := b (n+1)/t
    refine ⟨fun i => s i/t,fun i => m*s i-b i,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [s0]
    · exact div_self (ps n).ne'
    · simp [s1,t]
    · simp [s0,b0]
    · simp [m,t,(ps n).ne']
    · simp [s1,b1,m,t]
    · intro j _; constructor
      · dsimp only []; rw [harmonic j]; ring
      · rw [cost]; linarith only [congrArg (m*·) (harmonic j)]
  have ident p c (h : obs p c) : p=P ∧ c=C := by
    have before k : ∀ j<k,p j=P j ∧ c j=C j := by
      induction k with
      | zero => intro j hj; omega
      | succ k ih =>
        intro j hj; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|e
        · exact ih j lt
        subst j
        obtain ⟨a,u,l,r,src,l',r',src',steps⟩ := h (k+1)
        let t := s (k+2); let m := b (k+2)/t
        have known i (hi : i≤k+1) : a i=s i/t ∧ u i=m*s i-b i := by
          induction i using Nat.twoStepInduction with
          | zero => simp [l,l',s0,b0]
          | one => simp [src,src',s1,b1,t,m]
          | more i x y =>
            have lt : i<k := by omega
            obtain ⟨a₀,u₀⟩ := x (by omega); obtain ⟨a₁,u₁⟩ := y (by omega)
            obtain ⟨rp,rc⟩ := ih i lt; obtain ⟨hh,uu⟩ := steps i (by omega)
            rw [rp,a₀,a₁] at hh; rw [rp,rc,u₀,u₁,cost] at uu
            constructor
            · apply mul_left_cancel₀ (pp i).1.ne' (b := a (i+2));
              have hs : s (i+1)/t=(1-P i)*(s i/t)+P i*(s (i+2)/t) := by rw [harmonic i]; ring
              linarith only [hh,hs]
            · apply mul_left_cancel₀ (pp i).1.ne' (b := u (i+2));
              linarith only [uu,congrArg (m*·) (harmonic i)]
        obtain ⟨a₀,u₀⟩ := known k (by omega); obtain ⟨a₁,u₁⟩ := known (k+1) le_rfl
        obtain ⟨hh,uu⟩ := steps k (by omega)
        rw [a₀,a₁,r] at hh; rw [u₀,u₁,r'] at uu
        have nz := (ps (k+1)).ne'; have jump := sub_pos.mpr (inc (show k<k+2 by omega))
        have hk : p k=P k := by
          apply mul_right_cancel₀ jump.ne'; dsimp only [t] at hh; field_simp [nz] at hh
          linarith only [hh,harmonic k]
        refine ⟨hk,?_⟩; rw [hk] at uu; rw [cost]
        have boundary : m*s (k+2)=b (k+2) := div_mul_cancel₀ _ nz
        linarith only [uu,congrArg (m*·) (harmonic k),congrArg (P k*·) boundary]
    exact ⟨funext fun j => (before (j+1) j (by omega)).1,
      funext fun j => (before (j+1) j (by omega)).2⟩
  have char p c : obs p c ↔ p=P ∧ c=C :=
    ⟨ident p c,fun ⟨a,b⟩ => a ▸ b ▸ realizes⟩
  have positive j : 0<C j ↔ slope j<slope (j+1) := by
    dsimp only [C,P,slope]; rw [div_lt_div_iff₀ (pd _) (pd _)]
    have h := add_pos (pd j) (pd (j+1)); constructor
    · intro e; have v := mul_pos e h; field_simp [h.ne'] at v; linarith only [v]
    · intro e; apply (mul_pos_iff_of_pos_right h).mp
      field_simp [h.ne']; linarith only [e]
  refine ⟨char,⟨?_,?_⟩⟩
  · rintro ⟨p,c,ok,hit⟩; obtain ⟨rfl,rfl⟩ := ident p c hit
    exact strictMono_nat_of_lt_succ (fun j => (positive j).mp (ok j).2)
  · intro h; exact ⟨P,C,fun j => ⟨pp j,(positive j).mpr (h (Nat.lt_succ_self j))⟩,realizes⟩

end MathlibExt.Probability
