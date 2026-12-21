/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Square obstructions to ordered optional pairings

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan considers independent repetitions. The endpoint survey and exact
switching obstruction for two pairings are local. -/

@[expose] public section

namespace MathlibExt.Combinatorics.OptionalMatchingStageOrder
open Finset

/-- **Possible endpoints when each of two named switches may independently be skipped.**
Start at a named site, apply or skip the first pairing $s$, then apply or skip the
second pairing $t$. Only the resulting set of named endpoints is recorded, not the
choices or their probabilities. For disjoint perfect pairings the four outcomes at a
site are distinct, so the same readout is obtained from two independent fair switches.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan considers independent repetitions of randomized procedures. The
optional pairing survey is defined here. -/
def panel {I : Type*} [DecidableEq I] (s t : I → I) (i : I) : Finset I := {i,s i,t i,t (s i)}

private def valid {I : Type*} (s t : I → I) := Function.Involutive s ∧ Function.Involutive t ∧
  ∀ i,s i≠i ∧ t i≠i ∧ s i≠t i

private theorem double {I : Type*} [DecidableEq I] {s t : I → I} (h : valid s t) (i : I)
    (non : s (t i) ≠ t (s i)) : i∉panel s t (t (s i)) := by
  rcases h with ⟨ss,tt,clean⟩
  have neq : t (s i)≠i := by intro e; have v := congrArg t e; rw [tt] at v; exact (clean i).2.2 v
  have e₁ : s (t (s i))≠i := by
    intro e; have v := congrArg s e; rw [ss] at v; exact (clean (s i)).2.1 v
  have e₂ : t (t (s i))≠i := by rw [tt]; exact (clean i).1
  have e₃ : t (s (t (s i)))≠i := by
    intro e
    have v := congrArg t e
    rw [tt] at v
    have u := congrArg s v
    rw [ss] at u
    exact non u.symm
  simp [panel,Ne.symm neq,Ne.symm e₁,Ne.symm e₂,Ne.symm e₃]

private theorem recover {I : Type*} [DecidableEq I] {s t a b : I → I}
    (old : valid s t) (new : valid a b) (eq : ∀ i, panel s t i = panel a b i) (i : I)
    (distinct : s (t i) ≠ t (s i)) : a i = s i ∧ b i = t i := by
  have no := double old i distinct; let k := t (s i)
  have mem : k∈panel a b i := eq i ▸ (show k∈panel s t i by simp [k,panel])
  have deep : b (a i)=k := by
    rw [eq] at no; change i∉panel a b k at no; simp only [panel,mem_insert,mem_singleton] at mem
    rcases mem with h|h|h|h
    · exfalso; apply no; rw [h]; simp [panel]
    · exfalso; apply no; rw [h]; simp [panel,new.1 (i)]
    · exfalso; apply no; rw [h]; simp [panel,new.2.1 (i)]
    · exact h.symm
  have ak : a i∈panel s t i := (eq i).symm ▸ (show a i∈panel a b i by simp [panel])
  have bk : b i∈panel s t i := (eq i).symm ▸ (show b i∈panel a b i by simp [panel])
  simp only [panel,mem_insert,mem_singleton] at ak bk
  have ai : a i=s i := by
    rcases ak with e|e|e|e
    · exact False.elim ((new.2.2 i).1 e)
    · exact e
    · have next : k∈panel s t (t i) := by rw [eq,←e,←deep]; simp [panel]
      simp only [panel,mem_insert,mem_singleton] at next
      rcases next with z|z|z|z
      · have u := old.2.1.injective z; exact False.elim ((old.2.2 i).1 u)
      · exact False.elim (distinct z.symm)
      · rw [old.2.1] at z; have u := congrArg t z; dsimp [k] at u; rw [old.2.1] at u
        exact False.elim ((old.2.2 i).2.2 u)
      · have u := old.1.injective (old.2.1.injective z); exact False.elim ((old.2.2 i).2.1 u.symm)
    · change a i=k at e; exact False.elim ((new.2.2 (a i)).2.1 (deep.trans e.symm))
  refine ⟨ai,?_⟩
  rcases bk with e|e|e|e
  · exact False.elim ((new.2.2 i).2.1 e)
  · exact False.elim ((new.2.2 i).2.2 (ai.trans e.symm))
  · exact e
  · change b i=k at e; exact False.elim ((new.2.2 i).1 (new.2.1.injective (deep.trans e.symm)))

/-- **Four-site squares are precisely the obstruction to identifying the two optional stages.**
Each of two stages is a fixed-point-free involution on the sites. They give different
partners at every site. An observer knows the possible endpoints from every named start,
without knowing whether either stage was used. The ordered pair of stages is the only
such model fitting the survey exactly if and only if their two compositions in opposite
orders differ at every site. A coincidence closes the site and its three other endpoints
into a square on which the two stages can be exchanged independently of everything else.
No finite-size, connectedness, or transitivity assumption is imposed.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent choices in repeated randomized
experiments. The identification criterion for two optional matching stages is proved here. -/
theorem unique {I : Type*} [DecidableEq I] (s t : I → I) (ss : Function.Involutive s)
    (tt : Function.Involutive t) (partners : ∀ i, s i ≠ i ∧ t i ≠ i ∧ s i ≠ t i) :
    (∀ a b : I → I, Function.Involutive a → Function.Involutive b →
      (∀ i,a i≠i ∧ b i≠i ∧ a i≠b i) → (∀ i,panel s t i=panel a b i) → a=s ∧ b=t) ↔
      ∀ i,s (t i)≠t (s i) := by
  classical
  constructor
  · intro only i commute
    have S (x : I) : s (s x)=x := ss x
    have T (x : I) : t (t x)=x := tt x
    let Q := panel s t i
    have comm (j) (inQ : j∈Q) : s (t j)=t (s j) := by
      simp only [Q,panel,mem_insert,mem_singleton] at inQ
      rcases inQ with rfl|rfl|rfl|rfl
      · exact commute
      · rw [←commute,ss,ss]
      · rw [tt,commute,tt]
      · grind
    have closed (j) (inQ : j∈Q) : s j∈Q ∧ t j∈Q := by
      simp only [Q,panel,mem_insert,mem_singleton] at *
      rcases inQ with rfl|rfl|rfl|rfl <;> grind
    have ms (j) : s j∈Q ↔ j∈Q := ⟨fun h ↦ ss j ▸ (closed _ h).1,fun h ↦ (closed _ h).1⟩
    have mt (j) : t j∈Q ↔ j∈Q := ⟨fun h ↦ tt j ▸ (closed _ h).2,fun h ↦ (closed _ h).2⟩
    let a := fun j ↦ if j∈Q then t j else s j; let b := fun j ↦ if j∈Q then s j else t j
    have invA : Function.Involutive a := by intro j; by_cases m : j∈Q <;> simp [a,m,ms,mt,S,T]
    have invB : Function.Involutive b := by intro j; by_cases m : j∈Q <;> simp [b,m,ms,mt,S,T]
    have clean (j) : a j≠j ∧ b j≠j ∧ a j≠b j := by
      by_cases m : j∈Q <;> simp [a,b,m,(partners j).1,(partners j).2.1,(partners j).2.2,Ne.symm
          (partners j).2.2]
    have obs (j) : panel s t j=panel a b j := by
      by_cases m : j∈Q
      · ext x; simp [panel,a,b,m,mt,(comm j m)]; tauto
      · simp [panel,a,b,m,ms]
    have es := congrFun (only a b invA invB clean obs).1 i
    have mem : i∈Q := by simp [Q,panel]
    exact (partners i).2.2 (by simpa [a,mem] using es.symm)
  · intro non a b A B clean eq
    have h := fun i ↦ recover ⟨ss,tt,partners⟩ ⟨A,B,clean⟩ eq i (non i)
    exact ⟨funext (fun i ↦ (h i).1),funext (fun i ↦ (h i).2)⟩

end MathlibExt.Combinatorics.OptionalMatchingStageOrder
