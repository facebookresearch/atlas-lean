/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Function

/-- **Conditional expectations round independent CSP labels without losing value.**
Let the label set `A` be finite and the constraint set `C` finite. Each variable `i` has a
rational probability law $p_i$ on `A` (nonnegative, summing to one). Constraint `c` has a
rational weight $w_c$ and a local score $h_c$ that depends only on the labels of the variables
in its scope $J_c$; the score of an assignment `y` is $\sum_c w_c h_c(y)$. Averaging a function
over variable `i` replaces the label of `i` by `a` and takes the $p_i$-weighted sum over `a`.
For a list `L` of variables, the remaining value of an assignment is the score averaged over the
variables of `L`, the last one first; when `L` repeats no variable, it is the expected score when
the labels of the variables of `L` are redrawn independently and every other label is kept. Fix
a list `l` of variables, possibly with repetitions, and an assignment `x`.

* The remaining value of `x` for `l` equals $\sum_c w_c$ times $h_c$ averaged, at `x`, over the
  variables of `l` that lie in $J_c$, in their order in `l`.
* Some assignment `y` has score at least this remaining value and agrees with `x` at every
  variable outside `l`. For every split of `l` as `pre ++ i :: post` and every label `a`, the
  remaining value for `post` of `y` with the label of `i` set to `a` is at most that of `y`;
  this holds for every label `a`, including labels of zero probability under $p_i$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercises 7.20(a) and 7.21, pp. 198–199, which ask for random and
deterministic rounding of independent CSP labels. The local conditional-value formula and
monotone fixing certificate are proved here for finite rational weighted constraints; no
machine-time bound is asserted. -/
theorem conditional_csp_rounding {V A C : Type*} [DecidableEq V] [Fintype A]
    [Fintype C] (p : V → A → ℚ) (nn : ∀ i a, 0 ≤ p i a) (mass : ∀ i, (∑ a, p i a) = 1)
    (w : C → ℚ) (J : C → Finset V) (h : C → (V → A) → ℚ)
    (dep : ∀ c, DependsOn (h c) (↑(J c) : Set V)) (l : List V) (x : V → A) :
    let sample := fun i (g : (V → A) → ℚ) y => ∑ a, p i a * g (update y i a)
    let score := fun y => ∑ c, w c * h c y
    let rem := fun L : List V => L.foldr sample score
    rem l x = ∑ c, w c * (l.filter (fun i => decide (i ∈ J c))).foldr sample (h c) x ∧
      ∃ y : V → A, rem l x ≤ score y ∧ (∀ j ∉ l, y j = x j) ∧
        ∀ pre i post, l = pre ++ i :: post → ∀ a : A,
          rem post (update y i a) ≤ rem post y := by
  classical
  intro sample score rem
  have depAvg {g : (V → A) → ℚ} {T : Set V} (hg : DependsOn g T) i :
      DependsOn (sample i g) (T \ {i}) := by
    intro u v same; apply sum_congr rfl; intro a _; congr 1; apply hg; intro k hk
    by_cases eq : k=i
    · subst k; simp
    · rw [update_of_ne eq,update_of_ne eq]; exact same k ⟨hk,eq⟩
  have localize (g : (V → A) → ℚ) (T : Finset V) (hg : DependsOn g (T : Set V)) (L : List V) :
      DependsOn (L.foldr sample g) (T : Set V) ∧
        L.foldr sample g=(L.filter (fun i => decide (i∈T))).foldr sample g := by
    induction L with
    | nil => exact ⟨hg,rfl⟩
    | cons i L ih =>
      have depends := depAvg ih.1 i; refine ⟨depends.mono Set.sdiff_subset,?_⟩
      by_cases mem : i∈T
      · simp only [List.foldr_cons,List.filter_cons_of_pos,mem,decide_true,ih.2]
      · simp only [List.filter_cons,mem,decide_false,Bool.false_eq_true,ite_false,List.foldr_cons]
        funext u; change (∑ a,p i a*L.foldr sample g (update u i a))=_
        have e a : L.foldr sample g (update u i a)=L.foldr sample g u :=
          ih.1 fun j hj => update_of_ne (show j≠i by rintro rfl; exact mem hj) ..
        simp_rw [e]; rw [← sum_mul,mass,one_mul,ih.2]
  have linear (L : List V) y : rem L y=∑ c,w c*L.foldr sample (h c) y := by
    induction L generalizing y with
    | nil => rfl
    | cons i L ih =>
      change (∑ a,p i a*rem L (update y i a))=_; simp_rw [ih,mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro c _; dsimp only [List.foldr,sample]; rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
  refine ⟨?_,?_⟩
  · rw [linear]; exact sum_congr rfl fun c _ =>
      congrArg (w c * ·) (congrFun (localize _ _ (dep c) l).2 x)
  have forget (L : List V) : DependsOn (rem L) {j | j∉L} := by
    induction L with
    | nil => intro u v hx; exact congrArg score (funext fun j => hx j (by simp))
    | cons i L ih =>
      exact (depAvg ih i).mono (by intro j hj; simpa [List.mem_cons,and_comm] using hj)
  induction l generalizing x with
  | nil => exact ⟨x,le_rfl,fun _ _ => rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨b,_,best⟩ := exists_max_image (univ : Finset A)
      (fun a => rem L (update x i a)) ⟨x i, mem_univ _⟩
    obtain ⟨y,bound,same,opt⟩ := ih (update x i b)
    have e : rem L y=rem L (update x i b) := forget L (fun j hj => same j hj)
    have e' a : rem L (update y i a)=rem L (update x i a) := by
      apply forget L; intro j hj; by_cases eq : j=i
      · subst j; simp
      · simpa [eq] using same j hj
    have le := sum_le_sum (s := univ) fun a _ =>
      mul_le_mul_of_nonneg_left (best a (mem_univ a)) (nn i a)
    rw [← sum_mul,mass,one_mul] at le
    refine ⟨y,le.trans bound,?_,?_⟩
    · intro j hj; have hi : j≠i := fun eq => hj (eq ▸ List.mem_cons_self)
      rw [same j (fun hL => hj (List.mem_cons_of_mem _ hL)),update_of_ne hi]
    · intro pre k post eq a; cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq; obtain ⟨rfl,rfl⟩ := eq
        rw [e',e]; exact best a (mem_univ a)
      | cons j pre =>
        simp only [List.cons_append,List.cons.injEq] at eq; exact opt pre k post eq.2 a

end MathlibExt.Complexity
