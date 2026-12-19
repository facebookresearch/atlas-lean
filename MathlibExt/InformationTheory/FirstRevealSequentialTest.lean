/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset

private noncomputable def readBit {n : ℕ} (w : Fin n → Option Bool) : Option Bool :=
  if ∃ i,w i=some true then some true else if ∃ i,w i=some false then some false else none

/-- **Zero-error testing with a revealing symbol: least abstention at every length.**
Let $r_0,r_1\in(0,1)$. Under hypothesis $b\in\{0,1\}$, a word of length $n$ over the symbols
silent, $0$ and $1$ has probability $\prod_i m_b(w_i)$, where $m_b(\text{silent})=r_b$,
$m_b(b)=1-r_b$ and $m_b(1-b)=0$; these probabilities sum to one for every $b$ and $n$. A decision
family assigns to every length $n$ and word of that length either a bit or an abstention; the
choices at different lengths need not agree with each other. It is safe if it never returns
$1-b$ on a word of positive probability under hypothesis $b$. There is a safe family (return
$1$ if the word contains $1$, otherwise $0$ if it contains $0$, otherwise abstain) whose
probability of abstaining at length $n$ under hypothesis $b$ is $r_b^n$ for every $n$, so that
these probabilities sum over $n$ to $1/(1-r_b)$; at every length and under each hypothesis, its
abstention probability is at most that of any safe family. Moreover, for $\pi\in[0,1]$ and every
$n$, the least value over all maps $g$ from words of length $n$ to bits of
$\sum_w\bigl((1-\pi)\Pr_0(w)\,[g(w)=1]+\pi\Pr_1(w)\,[g(w)=0]\bigr)$ is
$\min((1-\pi)r_0^n,\pi r_1^n)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §16.3, p. 320, after (16.9)–(16.10), illustrates zero-error sequential
testing with two equally weighted two-point laws. The unequal silence probabilities, the
exact fixed-length optimum, and the abstention bound at every length for every safe decision
family are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem first_reveal_sequential_test (r : Bool → ℝ) (hr : ∀ b, r b ∈ Set.Ioo 0 1)
    {π : ℝ} (hπ : π ∈ Set.Icc 0 1) :
    let word := fun n => Fin n → Option Bool
    let mass := fun (b : Bool) {n : ℕ} (w : word n) =>
      ∏ i, (if w i=none then r b else if w i=some b then 1-r b else 0)
    let safe := fun (D : (n : ℕ) → word n → Option Bool) =>
      ∀ n b w, mass b w ≠ 0 → D n w ≠ some (!b)
    let tail := fun (D : (n : ℕ) → word n → Option Bool) b n =>
      ∑ w : word n, if D n w=none then mass b w else 0
    let risk := fun {n : ℕ} (g : word n → Bool) =>
      ∑ w, (if g w then (1-π)*mass false w else π*mass true w)
    (∀ b n, (∑ w : word n,mass b w)=1) ∧
      (∃ D, safe D ∧ (∀ b n,tail D b n=(r b)^n) ∧
        (∀ b, (∑' n,tail D b n)=(1-r b)⁻¹) ∧
        ∀ E, safe E → ∀ b n, tail D b n ≤ tail E b n) ∧
      ∀ n, IsLeast (Set.range (risk (n := n))) (min ((1-π)*(r false)^n) (π*(r true)^n)) := by
  classical
  intro word mass safe tail risk
  let silent := fun (n : ℕ) (_ : Fin n) => (none : Option Bool)
  have noneW (n : ℕ) b : mass b (silent n)=(r b)^n := by simp [mass,silent]
  have nn {n : ℕ} b (w : word n) : 0 ≤ mass b w := by
    apply prod_nonneg;intro i _;split_ifs <;> first | exact (hr b).1.le | linarith [(hr b).2]
  have excl {n : ℕ} (w : word n) b (h : ∃ i,w i=some (!b)) : mass b w=0 := by
    obtain ⟨i,hi⟩ := h;apply prod_eq_zero (mem_univ i);cases b <;> simp [hi]
  have norm b n : (∑ w : word n,mass b w)=1 := by
    dsimp only [mass,word]
    rw [←Fintype.prod_sum (fun (_ : Fin n) (a : Option Bool) =>
      if a=none then r b else if a=some b then 1-r b else 0)]
    simp only [Fintype.sum_option,Fintype.sum_bool]
    cases b <;> simp
  have readSafe : safe (fun _ w => readBit w) := by
    intro n b w hp;cases b
    · have no : ¬ ∃ i,w i=some true := fun e => hp (excl w false e)
      simp [readBit,no]
    · by_cases yes : ∃ i,w i=some true
      · simp [readBit,yes]
      · have no : ¬ ∃ i,w i=some false := fun e => hp (excl w true e)
        simp [readBit,no,yes]
  have empty {n : ℕ} (w : word n) : readBit w=none ↔ w=silent n := by
    constructor
    · intro h;funext i;cases e : w i with
      | none => rfl
      | some b =>
        cases b
        · have ex : ∃ j,w j=some false := ⟨i,e⟩;simp [readBit,ex] at h;split_ifs at h
        · have ex : ∃ j,w j=some true := ⟨i,e⟩;simp [readBit,ex] at h
    · rintro rfl;simp [readBit,silent]
  have T b n : tail (fun _ w => readBit w) b n=(r b)^n := by
    dsimp only [tail];simp only [empty,sum_ite_eq',mem_univ,ite_true,noneW]
  have sq (E : (n : ℕ) → word n → Option Bool) (se : safe E) n : E n (silent n)=none := by
    cases h : E n (silent n) with
    | none => rfl
    | some b =>
      have nz : mass (!b) (silent n) ≠ 0 := (noneW n _).symm ▸ (pow_pos (hr _).1 n).ne'
      have bad := se n (!b) (silent n) nz;simp [h] at bad
  refine ⟨norm,⟨_,readSafe,T,fun b => ?_,?_⟩,?_⟩
  · simp_rw [T];exact tsum_geometric_of_lt_one (hr b).1.le (hr b).2
  · intro E se b n;rw [T,←noneW n b]
    have h := single_le_sum (s := univ) (f := fun w : word n =>
      if E n w=none then mass b w else 0)
      (fun w _ => by split_ifs <;> first | exact nn _ _ | exact le_rfl)
      (mem_univ (silent n))
    simpa only [sq E se,ite_true,tail] using h
  · intro n
    let A := (1-π)*(r false)^n
    let B := π*(r true)^n
    let g (w : word n) := if w=silent n then decide (A ≤ B) else decide (∃ i,w i=some true)
    have silentCost (w : word n) (hw : w=silent n) :
        (if g w then (1-π)*mass false w else π*mass true w) = min A B := by
      subst w;simp only [g,ite_true,decide_eq_true_eq,noneW];split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
    have paid (w : word n) (hw : w ≠ silent n) :
        (if g w then (1-π)*mass false w else π*mass true w)=0 := by
      have e : ∃ i, w i ≠ none := Classical.not_forall.mp (fun h => hw (funext h))
      simp only [g,hw,ite_false,decide_eq_true_eq];split_ifs with h
      · rw [excl w false h,mul_zero]
      · obtain ⟨i,hi⟩ := e;have hf : w i=some false := by
          cases eq : w i with
          | none => exact False.elim (hi eq)
          | some b => cases b <;> first | rfl | exact False.elim (h ⟨i,eq⟩)
        rw [excl w true ⟨i,hf⟩,mul_zero]
    refine ⟨⟨g,?_⟩,?_⟩
    · dsimp only [risk];rw [sum_eq_single (silent n) (fun w _ hw => paid w hw) (by simp)]
      exact silentCost _ rfl
    · rintro _ ⟨f,rfl⟩
      have h := single_le_sum (s := univ) (f := fun w : word n =>
        if f w then (1-π)*mass false w else π*mass true w) (fun w _ => by
          split_ifs <;> exact mul_nonneg
            (by first | exact sub_nonneg.mpr hπ.2 | exact hπ.1) (nn _ _))
        (mem_univ (silent n))
      refine le_trans ?_ h;rw [noneW,noneW]
      split_ifs <;> first | exact min_le_left _ _ | exact min_le_right _ _

end InformationTheory
