/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Marginal work savings from precomputed formula gates -/

@[expose] public section
namespace ProbeCache
open Finset

/-- **A gate expansion has input leaves and binary internal occurrences carrying cache keys.**
Several occurrences may refer to the same already computed gate. The model charges one
unit for evaluating an internal occurrence and does not charge for reading an available value.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes circuits and gate
inputs. Defined here. -/
inductive Tree (I : Type*) where
  | input | gate (key : I) (l r : Tree I)

/-- **The path inventory has one key list per gate occurrence, including the occurrence itself.**
Paths run down from the output. Coincident lists retain their multiplicity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the circuit gate
model. Defined here. -/
def paths {I : Type*} : Tree I → List (List I)
  | .input => [] | .gate i l r => [i]::(paths l++paths r).map (i::·)

/-- **A cache hit avoids charging the current internal gate and both child expansions.**
All supplied keys stand for previously obtained correct gate values. The charge is for
this one expansion, not for creating or maintaining the cache.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines Boolean gate
evaluation. Defined here. -/
def work {I : Type*} [DecidableEq I] (C : Finset I) : Tree I → Nat
  | .input => 0 | .gate i l r => if i ∈ C then 0 else 1+work C l+work C r

/-- **A key's marginal gain counts its occurrences' affected paths not hit by the current cache.**
One path is counted once even when the proposed key occurs several times on it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the gate setting.
Defined here. -/
def gain {I : Type*} [DecidableEq I] (C : Finset I) (i : I) (t : Tree I) :=
  (paths t).countP (fun p => decide (i ∈ p ∧ ∀ j ∈ p,j ∉ C))

/-- **Precomputation has diminishing marginal work savings, with an exact equality criterion.**
The remaining cost counts unhit paths. Adding one key saves its marginal count exactly.
For nested caches the gain falls strictly precisely when a path hit by the proposed key
and missed by the smaller cache is already hit by the larger one. Input leaves do not
contribute, and this statement permits repeated labels.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines circuit evaluation.
Proved here. -/
theorem savings {I : Type*} [DecidableEq I] (C D : Finset I) (sub : C ⊆ D) (i : I) (t : Tree I) :
    work C t=(paths t).countP (fun p => decide (∀ j ∈ p,j ∉ C)) ∧
    work (insert i C) t+gain C i t=work C t ∧ gain D i t≤gain C i t ∧
    (gain D i t=gain C i t ↔ ¬∃ p ∈ paths t,i ∈ p ∧ (∀ j ∈ p,j ∉ C) ∧ ∃ j ∈ p,j ∈ D) := by
  classical
  let clean (S : Finset I) (p : List I) := decide (∀ j ∈ p,j ∉ S)
  have actual (S : Finset I) (v : Tree I) : work S v=(paths v).countP (clean S) := by
    induction v with
    | input => rfl
    | gate k l r il ir =>
      have head (p : List I) : clean S (k::p)=(!decide (k ∈ S) && clean S p) := by simp [clean]
      by_cases mem : k ∈ S <;>
        simp [work,paths,mem,clean,List.countP_map,List.countP_append,Function.comp_def] at *
      omega
  let g (S : Finset I) (p : List I) := decide (i ∈ p ∧ ∀ j ∈ p,j ∉ S)
  let lost (p : List I) := g C p && !g D p
  have part (s : List (List I)) : s.countP (clean (insert i C))+s.countP (g C)=s.countP (clean C) ∧
      s.countP (g D)+s.countP lost=s.countP (g C) := by
    induction s with
    | nil => simp
    | cons p s ih =>
      have nd : clean D p=true → clean C p=true := by simp [clean]; grind
      have split (S : Finset I) : g S p=(decide (i ∈ p) && clean S p) := by simp [g,clean]
      have ins : clean (insert i C) p=(!decide (i ∈ p) && clean C p) := by simp [clean]; grind
      dsimp only [lost] at ih
      simp only [List.countP_cons,lost,split,ins]; cases c : clean C p <;> cases d : clean D p <;>
        by_cases m : i ∈ p <;> simp_all <;> omega
  have h := part (paths t); rw [actual,actual]
  have less : (paths t).countP (g D)≤(paths t).countP (g C) := by omega
  refine ⟨rfl,h.1,less,?_⟩
  change (paths t).countP (g D)=(paths t).countP (g C) ↔ _
  rw [show (paths t).countP (g D)=(paths t).countP (g C) ↔ (paths t).countP lost=0 by omega,
    List.countP_eq_zero]; simp [lost,g]; grind

end ProbeCache
