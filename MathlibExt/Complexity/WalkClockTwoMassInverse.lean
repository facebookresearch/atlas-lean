/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def pos (S : Finset ℕ) (j : ℕ) : ℤ := (j:ℤ)-2*(S ∩ range j).card

private def paths (d t : ℕ) := (range t).powerset.filter (fun S => pos S t=d ∧
  ∀ j<t, |pos S j|<(d:ℤ))

private lemma early (d : ℕ) (hd : 2 ≤ d) :
    (∀ t<d,paths d t=∅) ∧ paths d d={∅} ∧
      paths d (d+2)=(range d).image (fun i : ℕ => {i}) := by
  classical
  constructor
  · intro t td; apply eq_empty_iff_forall_notMem.mpr; intro S hs
    have e := (mem_filter.mp hs).2.1; dsimp [pos] at e; omega
  constructor
  · ext S; constructor
    · intro hs; obtain ⟨sub,e,_⟩ := mem_filter.mp hs; rw [mem_powerset] at sub
      dsimp only [pos] at e; rw [inter_eq_left.mpr sub] at e
      exact mem_singleton.mpr (card_eq_zero.mp (by omega))
    · simp only [mem_singleton]; rintro rfl; apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (empty_subset _),by simp [pos],?_⟩
      intro j hj; simpa [pos] using hj
  · ext S; constructor
    · intro hs; obtain ⟨sub,e,lt⟩ := mem_filter.mp hs; rw [mem_powerset] at sub
      dsimp only [pos] at e; rw [inter_eq_left.mpr sub] at e; push_cast at e
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
      refine mem_image.mpr ⟨i,?_,rfl⟩; by_contra no
      have h := lt d (by omega); dsimp only [pos] at h
      rw [singleton_inter_of_notMem no,card_empty] at h; simp at h
    · rintro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; have id := mem_range.mp hi
      have it : i∈range (d+2) := mem_range.mpr (by omega)
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr it),?_,?_⟩
      · dsimp only [pos]; rw [singleton_inter_of_mem it,card_singleton]; push_cast; ring
      · intro j hj; dsimp only [pos]; rw [abs_lt]; by_cases m : i∈range j
        · rw [singleton_inter_of_mem m,card_singleton]; have ij := mem_range.mp m
          push_cast; omega
        · rw [singleton_inter_of_notMem m,card_empty]; have ji := not_lt.mp (mt mem_range.mpr m)
          push_cast; omega

/-- **A symmetric exit clock identifies its barrier and the unordered step biases.**
A nearest-neighbor walk starts at zero, steps up independently with probability
$p\in(0,1)$, and stops at either of the integer barriers $\pm d$, where $d\ge2$.
Its first positive duration mass is $p^d+(1-p)^d$ at time $d$. The mass at $d+2$ is
$d p(1-p)$ times that first mass. Two such clocks have the same duration probabilities
exactly when the barriers agree and the biases agree up to reflection. No observation
of which barrier was reached is required. In the finite sums a path is encoded by
its set of backward steps relative to the endpoint under consideration.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.22, p. 374, asks for the mean exit time of the fair walk
with two barriers. Identification from the first two possible duration masses for a biased walk
is proved here. -/
theorem walk_clock_two_mass_inverse (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let pos := fun (S : Finset ℕ) (j : ℕ) => (j:ℤ)-2*(S ∩ range j).card
    let P := fun (a t : ℕ) (q : ℝ) => ∑ S∈(range t).powerset with
      pos S t=a ∧ ∀ j<t,|pos S j|<(a:ℤ), q^(t-S.card)*(1-q)^S.card
    let H := fun a t q => P a t q+P a t (1-q)
    IsLeast {t | 0<H d t p} d ∧ H d d p=p^d+(1-p)^d ∧
      H d (d+2) p=(d:ℝ)*p*(1-p)*H d d p ∧
      ∀ a,2≤a → ∀ q∈Set.Ioo (0:ℝ) 1,(∀ t,H a t q=H d t p) ↔ a=d ∧ (q=p ∨ q=1-p) := by
  intro v P H
  have first a (ha : 2≤a) t (q : ℝ) :
      (t<a → P a t q=0) ∧ P a a q=q^a ∧ P a (a+2) q=a*q^(a+1)*(1-q) := by
    have e := early a ha; change (t<a → (∑ S∈paths a t,q^(t-S.card)*(1-q)^S.card)=0) ∧ _
    refine ⟨fun ht => by rw [e.1 _ ht,sum_empty],?_,?_⟩
    · change (∑ S∈paths a a,q^(a-S.card)*(1-q)^S.card)=_; rw [e.2.1]; simp
    · change (∑ S∈paths a (a+2),q^(a+2-S.card)*(1-q)^S.card)=_; rw [e.2.2]
      rw [sum_image (fun x _ y _ h => singleton_inj.mp h)]; simp [nsmul_eq_mul]; ring
  have both a (ha : 2≤a) q (pq : q∈Set.Ioo (0:ℝ) 1) :
      IsLeast {t | 0<H a t q} a ∧ H a a q=q^a+(1-q)^a ∧ H a (a+2) q=a*q*(1-q)*H a a q := by
    have f := first a ha a q; have g := first a ha a (1-q)
    have e : H a a q=q^a+(1-q)^a := by dsimp only [H]; rw [f.2.1,g.2.1]
    refine ⟨⟨?_,?_⟩,e,?_⟩
    · change 0<H a a q; rw [e]; exact add_pos (pow_pos pq.1 _) (pow_pos (sub_pos.mpr pq.2) _)
    · intro t ht; by_contra! lt; change 0<H a t q at ht; dsimp only [H] at ht
      rw [(first a ha t q).1 lt,(first a ha t (1-q)).1 lt] at ht; linarith
    · rw [e]; dsimp only [H]; rw [f.2.2,g.2.2,pow_succ,pow_succ]; ring
  obtain ⟨ld,ed,nd⟩ := both d hd p hp; refine ⟨ld,ed,nd,?_⟩
  intro a ha q hq; obtain ⟨la,_,na⟩ := both a ha q hq; constructor
  · intro h; have sets : {t | 0<H a t q}={t | 0<H d t p} := by
        ext t; simp only [Set.mem_ofPred_eq,h]
    rw [sets] at la; have ad := la.unique ld; subst a; refine ⟨rfl,?_⟩
    rw [h,h,nd] at na; have nz : H d d p≠0 := (show 0<H d d p from ld.1).ne'
    have e := mul_right_cancel₀ nz na; have pd : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have eq : p*(1-p)=q*(1-q) := by apply mul_left_cancel₀ pd.ne'; linarith only [e]
    have fact : (q-p)*(q-(1-p))=0 := by nlinarith only [eq]
    exact (mul_eq_zero.mp fact).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro ⟨rfl,h|h⟩ t
    · rw [h]
    · rw [h]; dsimp only [H]; rw [show 1-(1-p)=p by ring,add_comm]

end MathlibExt.Probability
