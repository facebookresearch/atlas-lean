/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.HierarchicalPiTerms

/-!
# Tests for hierarchical π-terms being depth-bounded

A concrete two-node hierarchy on `Fin 2`, with `1` below `0`, exercises the definitions
behind `Hierarchical.depthBounded`: `ν(0).ν(1).P` over a communicating body `P` satisfies
`IncreasingFrom` and `TCompatible` and has nesting `2`, while the same term with the labels
swapped is not increasing. A plain running example with one restriction has nesting `1` and
depth at most `1`, and the main theorem is applied to it under an explicit hierarchy
hypothesis. Finally, a root-only hierarchy on `Unit` with the trivial consistent annotation
shows the main theorem applies non-vacuously: `.nil` is hierarchical, hence depth-bounded,
since only `.nil` is reachable from it and it is `𝒯`-compatible.
-/

namespace CSLibExtTest.ComputerScience.HierarchicalPiTerms

open Cslib.PiCalculus.Annotated
open Relation

/-- Parent map of the two-node hierarchy: `0` is the root, `1` sits below `0`. -/
def exParent (t : Fin 2) : Option (Fin 2) := if t = 0 then none else some 0

/-- The root has no parent. -/
theorem exParent_zero : exParent 0 = none := rfl

/-- `1` sits below `0`. -/
theorem exParent_one : exParent 1 = some 0 := rfl

/-- A `Fin 2` element other than `0` is `1`. -/
theorem fin2_eq_one_of_ne_zero {t : Fin 2} (ht : t ≠ 0) : t = 1 := by
  have h0 : (0 : Fin 2).val = 0 := rfl
  have h1 : (1 : Fin 2).val = 1 := rfl
  have h2 := t.isLt
  have hne : t.val ≠ 0 := fun hv => ht (Fin.ext (by rw [hv, h0]))
  have hv : t.val = 1 := by omega
  exact Fin.ext (by rw [hv, h1])

/-- The parent map only relates `1` below `0`. -/
theorem exParent_eq_some {s t : Fin 2} (h : exParent t = some s) : s = 0 ∧ t = 1 := by
  by_cases ht : t = 0
  · subst ht
    rw [exParent_zero] at h
    cases h
  · have hif : exParent t = some 0 := by simp [exParent, ht]
    rw [hif] at h
    cases h
    exact ⟨rfl, fin2_eq_one_of_ne_zero ht⟩

/-- Ancestor chains in the two-node hierarchy only relate `1` below `0`. -/
theorem exParent_transGen {a b : Fin 2}
    (h : TransGen (fun s t => exParent t = some s) a b) : a = 0 ∧ b = 1 := by
  induction h with
  | single h => exact exParent_eq_some h
  | tail _ hR ih =>
    obtain ⟨_, hm1⟩ := ih
    obtain ⟨hm0, _⟩ := exParent_eq_some hR
    have h10 : (1 : Fin 2) = 0 := by rw [← hm1, hm0]
    exact absurd h10 (by decide)

/-- The two-node hierarchy: `0` is the root, `1` sits below `0`. -/
def exHierarchy : Hierarchy (Fin 2) where
  parent := exParent
  acyclic := by
    intro t ht
    obtain ⟨ha, hb⟩ := exParent_transGen ht
    have h01 : (0 : Fin 2) = 1 := by rw [← ha, hb]
    exact absurd h01 (by decide)

/-- `1` lies strictly below `0`. -/
theorem exLt_zero_one : exHierarchy.Lt 0 1 := TransGen.single exParent_one

/-- `0` does not lie strictly below `1`. -/
theorem exLt_not_one_zero : ¬ exHierarchy.Lt 1 0 := by
  intro h
  obtain ⟨ha, _⟩ := exParent_transGen h
  exact absurd ha (by decide)

/-- A communicating body: an output `c0⟨c1⟩.0` in parallel with an input `c0(x).0`. -/
def commBody : Proc (Fin 2) :=
  .par (.choice (.prefix (.out (.const 0) (.const 1)) .nil))
    (.choice (.prefix (.inp (.const 0)) .nil))

/-- The body can communicate. -/
theorem commBody_reduces : Reduces commBody (.par .nil .nil) :=
  .comm (.prefix _ _) (.prefix _ _) .nil .nil

/-- Nested restrictions with increasing labels over the communicating body. -/
def nestedOcc : Proc (Fin 2) := .nu 0 (.nu 1 commBody)

/-- The nesting counts both restrictions. -/
theorem nestedOcc_nestNu : nestedOcc.nestNu = 2 := rfl

/-- The nested term has increasing labels. -/
theorem nestedOcc_increasing : nestedOcc.IncreasingFrom exHierarchy.Lt none := by
  simp only [nestedOcc, commBody, Proc.IncreasingFrom]
  refine ⟨fun s hs => absurd hs (Option.not_mem_none s), ?_, trivial, trivial⟩
  intro s hs
  rw [Option.mem_def] at hs
  cases hs
  exact exLt_zero_one

/-- The nested term is `𝒯`-compatible, witnessed by itself. -/
theorem nestedOcc_tcompatible : TCompatible exHierarchy nestedOcc :=
  ⟨nestedOcc, .refl _, nestedOcc_increasing⟩

/-- The same term with the labels in the wrong order. -/
def swappedOcc : Proc (Fin 2) := .nu 1 (.nu 0 commBody)

/-- Mislabeled nesting is not increasing: `0` is not below `1`. -/
theorem swappedOcc_not_increasing : ¬ swappedOcc.IncreasingFrom exHierarchy.Lt none := by
  simp only [swappedOcc, commBody, Proc.IncreasingFrom]
  intro h
  obtain ⟨_, h10, _⟩ := h
  exact exLt_not_one_zero (h10 1 (Option.mem_def.mpr rfl))

/-- A plain running example: two choices communicating on a restricted channel. -/
def runningExample : Term :=
  .nu () (.par (.choice (.prefix (.out (.var 0) (.const 1)) .nil))
    (.choice (.prefix (.inp (.var 0)) .nil)))

/-- The running example nests one restriction. -/
theorem runningExample_nestNu : runningExample.nestNu = 1 := rfl

/-- The running example can communicate under the restriction. -/
theorem runningExample_reduces : Reduces runningExample (.nu () (.par .nil .nil)) :=
  .nu () (.comm (.prefix _ _) (.prefix _ _) .nil .nil)

/-- The depth of the running example is at most its nesting. -/
theorem runningExample_depth_le : runningExample.depth ≤ 1 := by
  calc runningExample.depth ≤ runningExample.nestNu :=
        Nat.sInf_le ⟨runningExample, .refl _, rfl⟩
    _ = 1 := runningExample_nestNu

/-- The main theorem applied to the running example under an explicit hierarchy hypothesis. -/
theorem runningExample_depthBounded (h : Hierarchical runningExample) :
    DepthBounded runningExample :=
  Hierarchical.depthBounded h

/-- Parent map of the root-only hierarchy: every base type is a root. -/
def unitParent (_ : Unit) : Option Unit := none

/-- Ancestor chains in the root-only hierarchy are impossible. -/
theorem unitParent_transGen {a b : Unit}
    (h : TransGen (fun s t => unitParent t = some s) a b) : False := by
  induction h with
  | single h => simp [unitParent] at h
  | tail _ h2 _ => simp [unitParent] at h2

/-- The root-only hierarchy on `Unit`: the single base type is a root. -/
def unitHierarchy : Hierarchy Unit where
  parent := unitParent
  acyclic := by
    intro t ht
    exact unitParent_transGen ht

mutual
/-- Relabeling `Unit` labels is the identity on terms: there is only one label. -/
theorem relabel_unit_proc (P : Proc Unit) : P.relabel (fun _ : Unit => ()) = P := by
  match P with
  | .nil => rfl
  | .nu t P =>
    cases t
    simp [Proc.relabel, relabel_unit_proc P]
  | .par P Q => simp [Proc.relabel, relabel_unit_proc P, relabel_unit_proc Q]
  | .choice M => simp [Proc.relabel, relabel_unit_choice M]
  | .repl M => simp [Proc.relabel, relabel_unit_choice M]
/-- Relabeling `Unit` labels is the identity on choices. -/
theorem relabel_unit_choice (M : Choice Unit) :
    M.relabel (fun _ : Unit => ()) = M := by
  match M with
  | .nil => rfl
  | .prefix π P => simp [Choice.relabel, relabel_unit_proc P]
  | .sum M N => simp [Choice.relabel, relabel_unit_choice M, relabel_unit_choice N]
end

/-- Erasure is the identity on `Unit`-annotated terms. -/
theorem erase_unit (P : Proc Unit) : P.erase = P := relabel_unit_proc P

/-- The trivial consistent annotation over `Unit`: labels carry no information, so the next
annotation is the plain target itself. -/
def unitConsistent : ConsistentAnnotation Unit where
  next := fun _ Q _ => Q
  erase_next := fun _ Q _ => erase_unit Q
  reduces_next := fun A Q h => by
    have hA := erase_unit A
    rw [hA] at h
    exact h

/-- **Inert choices.** Only the empty choice and sums of inert choices are inert; a prefixed
branch could fire. -/
def ChoiceInert : Choice Unit → Prop
  | .nil => True
  | .prefix _ _ => False
  | .sum M N => ChoiceInert M ∧ ChoiceInert N

/-- **Inert terms.** A term is inert when it offers no fireable prefix: every active choice is
inert. Inert terms never reduce. -/
def Inert : Proc Unit → Prop
  | .nil => True
  | .nu _ P => Inert P
  | .par P Q => Inert P ∧ Inert Q
  | .choice M => ChoiceInert M
  | .repl M => ChoiceInert M

mutual
/-- Renaming preserves inertness of terms: it acts only on names. -/
theorem inert_rename (f : ℕ → Cslib.PiCalculus.Name → Cslib.PiCalculus.Name) (k : ℕ)
    (P : Proc Unit) :
    Inert (P.rename f k) ↔ Inert P := by
  match P with
  | .nil => simp [Proc.rename, Inert]
  | .nu t P => simp [Proc.rename, Inert, inert_rename f (k + 1) P]
  | .par P Q => simp [Proc.rename, Inert, inert_rename f k P, inert_rename f k Q]
  | .choice M => simp [Proc.rename, Inert, choiceInert_rename f k M]
  | .repl M => simp [Proc.rename, Inert, choiceInert_rename f k M]
/-- Renaming preserves inertness of choices. -/
theorem choiceInert_rename (f : ℕ → Cslib.PiCalculus.Name → Cslib.PiCalculus.Name)
    (k : ℕ) (M : Choice Unit) :
    ChoiceInert (M.rename f k) ↔ ChoiceInert M := by
  match M with
  | .nil => simp [Choice.rename, ChoiceInert]
  | .prefix π P => simp [Choice.rename, ChoiceInert]
  | .sum M N =>
    simp [Choice.rename, ChoiceInert, choiceInert_rename f k M, choiceInert_rename f k N]
end

mutual
/-- Structural congruence preserves inertness of terms. -/
theorem inert_of_cong {P Q : Proc Unit} (h : Cong P Q) : Inert P ↔ Inert Q := by
  match h with
  | .refl P => exact Iff.rfl
  | .symm h1 => exact (inert_of_cong h1).symm
  | .trans h1 h2 => exact (inert_of_cong h1).trans (inert_of_cong h2)
  | .par_comm P Q => simp only [Inert, and_comm]
  | .par_assoc P Q R => simp only [Inert, and_assoc]
  | .par_nil P => simp [Inert]
  | .choice_nil => simp [Inert, ChoiceInert]
  | .nu_nil t => simp [Inert]
  | .nu_swap s t P => simp only [Inert, Proc.swap, inert_rename]
  | .repl_unfold M => simp [Inert]
  | .scope t P Q => simp only [Inert, Proc.lift, inert_rename]
  | .nu_cong t h1 => simpa [Inert] using inert_of_cong h1
  | .par_cong h1 h2 => simpa [Inert] using and_congr (inert_of_cong h1) (inert_of_cong h2)
  | .choice_cong h1 => simpa [Inert] using choiceInert_of_choiceCong h1
  | .repl_cong h1 => simpa [Inert] using choiceInert_of_choiceCong h1
/-- Structural congruence preserves inertness of choices. -/
theorem choiceInert_of_choiceCong {M N : Choice Unit} (h : ChoiceCong M N) :
    ChoiceInert M ↔ ChoiceInert N := by
  match h with
  | .refl M => exact Iff.rfl
  | .symm h1 => exact (choiceInert_of_choiceCong h1).symm
  | .trans h1 h2 => exact (choiceInert_of_choiceCong h1).trans (choiceInert_of_choiceCong h2)
  | .sum_comm M N => simp only [ChoiceInert, and_comm]
  | .sum_assoc M N L => simp only [ChoiceInert, and_assoc]
  | .sum_nil M => simp [ChoiceInert]
  | .sum_cong h1 h2 =>
    simpa [ChoiceInert] using and_congr (choiceInert_of_choiceCong h1)
      (choiceInert_of_choiceCong h2)
  | .prefix_cong π h1 => simp [ChoiceInert]
end

/-- An offered branch is never inert: offering means having a prefixed branch. -/
theorem offers_not_inert {M : Choice Unit} {π : Prefix} {P : Proc Unit}
    (h : M.Offers π P) : ¬ ChoiceInert M := by
  induction h with
  | «prefix» _ _ => simp [ChoiceInert]
  | left _ _ ih => simp [ChoiceInert, ih]
  | right _ _ ih => simp [ChoiceInert, ih]

/-- Inert terms never reduce: communication and `τ`-steps need offered branches, and the
closure rules preserve inertness. -/
theorem inert_not_reduces {P Q : Proc Unit} (h : Reduces P Q) : ¬ Inert P := by
  induction h with
  | comm hM hN _ _ =>
    have ho := offers_not_inert hM
    simp [Inert, ho]
  | tau _ => simp [Inert, ChoiceInert]
  | par _ _ ih => simp [Inert, ih]
  | nu _ _ ih => simp [Inert, ih]
  | cong hC _ _ ih => exact fun hP => ih ((inert_of_cong hC).mp hP)

/-- The empty term never reduces. -/
theorem nil_not_reduces {Q : Proc Unit} (h : Reduces .nil Q) : False :=
  inert_not_reduces h True.intro

/-- Only `.nil` is reachable from `.nil` along the trivial annotation: there are no steps. -/
theorem reach_nil {B : Proc Unit} (h : ReflTransGen unitConsistent.Step .nil B) :
    B = .nil := by
  induction h with
  | refl => rfl
  | tail _ hStep ih =>
    subst ih
    obtain ⟨Q, hQ, -⟩ := hStep
    exact (nil_not_reduces hQ).elim

/-- The empty term is `𝒯`-compatible under any hierarchy, witnessed by itself. -/
theorem nil_tcompatible {T : Type*} (H : Hierarchy T) : TCompatible H (.nil : Proc T) := ⟨.nil, .refl _, trivial⟩

/-- Every term reachable from `.nil` along the trivial annotation is `𝒯`-compatible: only
`.nil` is reachable. -/
theorem reach_nil_tcompatible (B : Proc Unit)
    (hB : ReflTransGen unitConsistent.Step .nil B) : TCompatible unitHierarchy B := by
  have hBeq := reach_nil hB
  subst hBeq
  exact nil_tcompatible unitHierarchy

/-- The empty term is hierarchical: annotate it by the root-only hierarchy and lift reductions
trivially. -/
theorem nil_hierarchical : Hierarchical (.nil : Term) :=
  ⟨Unit, inferInstance, unitHierarchy, .nil, unitConsistent, rfl, reach_nil_tcompatible⟩

/-- The main theorem, closed over `.nil`: the empty term is depth-bounded. -/
theorem nil_depthBounded : DepthBounded (.nil : Term) :=
  Hierarchical.depthBounded nil_hierarchical

end CSLibExtTest.ComputerScience.HierarchicalPiTerms
