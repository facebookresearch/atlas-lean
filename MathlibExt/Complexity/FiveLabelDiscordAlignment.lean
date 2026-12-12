/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem threeForZero {I : Type*} (d : I → ℝ) (ne : ∀ i, d i ≠ 0)
    (inj : Function.Injective (fun i => |d i|)) (s : Finset I) (live : s.Nonempty)
    (zero : ∑ i ∈ s, d i = 0) : 3 ≤ s.card := by
  classical
  have pos := card_pos.mpr live
  by_contra! small; have cases : s.card=1 ∨ s.card=2 := by omega
  rcases cases with one|two
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one; simp only [sum_singleton] at zero; exact ne i zero
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
    have z : d i+d j=0 := by simpa [ij] using zero
    have sign : d i= -d j := by linarith only [z]
    exact ij (inj (show |d i|=|d j| by rw [sign,abs_neg]))

/-- **Local anonymity of disagreement margins costs only a global swap on at most five labels.**
Draw independently from two categorical laws. For each label record the sum and absolute
difference of the two directional disagreement probabilities; the orientation can be
lost separately at every label. Suppose the combined source mass at each label is below
one, and the absolute source imbalances are nonzero and pairwise distinct. Through five
labels all the local source assignments align up to a single exchange. Six labels can
sustain two independent balanced triples.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about coincidence of two independent cube
samples. The five-label alignment threshold for locally unoriented disagreement margins is
proved here. -/
theorem five_label_discord_alignment {I : Type*} [Fintype I] (small : Fintype.card I ≤ 5)
    (p q P Q : I → ℝ) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (sP : ∑ i, P i = 1)
    (light : ∀ i, p i + q i < 1) (light' : ∀ i, P i + Q i < 1) (nonzero : ∀ i, p i ≠ q i)
    (distinct : Function.Injective (fun i => |p i - q i|)) :
    let obs := fun x y : ℝ => (x*(1-y)+y*(1-x),|x*(1-y)-y*(1-x)|)
    (∀ i,obs (P i) (Q i)=obs (p i) (q i)) ↔ (P=p ∧ Q=q) ∨ (P=q ∧ Q=p) := by
  classical
  intro obs
  constructor
  · intro h; let d := fun i => p i-q i
    have pair i : (P i=p i ∧ Q i=q i) ∨ (P i=q i ∧ Q i=p i) := by
      have e := h i; dsimp only [obs] at e; rw [Prod.mk.injEq] at e
      have clean (x y : ℝ) : x*(1-y)-y*(1-x)=x-y := by ring
      obtain ⟨s,b⟩ := e; rw [clean,clean] at b
      have sq := congrArg (fun t : ℝ => t^2) b; simp only [sq_abs] at sq
      have same : (1-P i-Q i)^2=(1-p i-q i)^2 := by linear_combination sq-2*s
      have add := (sq_eq_sq₀ (by linarith only [light' i] : 0≤1-P i-Q i)
        (by linarith only [light i] : 0≤1-p i-q i)).mp same
      rcases abs_eq_abs.mp b with e|e
      · exact Or.inl ⟨by linarith only [e,add],by linarith only [e,add]⟩
      · exact Or.inr ⟨by linarith only [e,add],by linarith only [e,add]⟩
    let A := univ.filter fun i => P i=p i
    have keep i : i∈A ↔ P i=p i := by simp [A]
    have other i (h : i∉A) : P i=q i ∧ Q i=p i :=
      (pair i).resolve_left (fun e => h ((keep i).mpr e.1))
    have stay i (h : i∈A) : P i=p i ∧ Q i=q i := (pair i).resolve_right
      (fun e => nonzero i (((keep i).mp h).symm.trans e.1))
    have za : (∑ i∈A,d i)=0 := by
      have eq : ∀ i,(if i∈A then d i else 0)=P i-q i := by
        intro i; split <;> rename_i h
        · rw [(stay _ h).1]
        · rw [(other _ h).1,sub_self]
      have sum := Finset.sum_congr (s₁ := univ) rfl (fun i _ => eq i)
      simpa [sum_ite_mem,sum_sub_distrib,sP,sq] using sum
    have whole : ∑ i,d i=0 := by simp [d,sum_sub_distrib,sp,sq]
    have zb : (∑ i∈Aᶜ,d i)=0 := by have e := sum_add_sum_compl A d; linarith only [e,za,whole]
    have nj i : d i≠0 := sub_ne_zero.mpr (nonzero i)
    by_cases a : A.Nonempty
    · by_cases b : Aᶜ.Nonempty
      · have x := threeForZero d nj distinct A a za
        have y := threeForZero d nj distinct Aᶜ b zb
        have c := card_add_card_compl A; omega
      · left; have eq := not_nonempty_iff_eq_empty.mp b
        have all i : i∈A := by
          by_contra h; have m : i∈Aᶜ := mem_compl.mpr h; rw [eq] at m; simp at m
        exact ⟨funext fun i => (stay i (all i)).1,funext fun i => (stay i (all i)).2⟩
    · right; have eq := not_nonempty_iff_eq_empty.mp a; have no i : i∉A := by rw [eq]; simp
      exact ⟨funext fun i => (other i (no i)).1,funext fun i => (other i (no i)).2⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) i
    · rfl
    · dsimp only [obs]; rw [add_comm,abs_sub_comm]

end MathlibExt.Probability
