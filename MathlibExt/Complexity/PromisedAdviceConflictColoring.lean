/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Advice colors for finite families of partially specified verdicts -/

@[expose] public section
namespace PromiseAdvice
open Finset

/-- **Two worlds conflict if they require opposite answers on the same promised input.**
A missing entry imposes no constraint. Conflicts are symmetric and irreflexive even if
promise sets differ from world to world.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1.1, Definition 6.9, machines taking advice, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes a shared advice
message for a family of inputs. Defined here. -/
def graph {V X : Type*} (R : V → X → Option Bool) : SimpleGraph V where
  Adj u v := ∃ x b,R u x=some b ∧ R v x=some (!b)
  symm := by constructor; rintro u v ⟨x,b,hu,hv⟩; exact ⟨x,!b,hv,by simpa using hu⟩
  loopless := by constructor; rintro u ⟨x,b,h,j⟩; cases b <;> simp_all

/-- **One deterministic advice message is selected per world, before the input is known.**
The common decoder receives that message and the input. It need only match prescribed
bits; its behavior outside the promise is unrestricted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1.1, Definition 6.9, machines taking advice, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines advice-dependent
decisions. Defined here. -/
def Fits {V X : Type*} (R : V → X → Option Bool) (k : Nat) := ∃ enc : V → Fin k,
  ∃ dec : Fin k → X → Bool, ∀ u x b,R u x=some b → dec (enc u) x=b

/-- **A $k$-message advice scheme exists exactly when the conflict graph is $k$-colorable.**
This includes zero messages for an empty world type. The graph condition concerns a
single message across all inputs, not an independently chosen message at each input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1.1, Definition 6.9, machines taking advice, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines advice independent of
the individual input. Proved here. -/
theorem colors {V X : Type*} (R : V → X → Option Bool) (k : Nat) :
    Fits R k ↔ (graph R).Colorable k := by
  classical
  constructor
  · rintro ⟨c,d,ok⟩; refine ⟨SimpleGraph.Coloring.mk c ?_⟩; rintro u v ⟨x,b,hu,hv⟩ eq
    have l := ok _ _ _ hu; have r := ok _ _ _ hv; cases b <;> grind
  · rintro ⟨c⟩; refine ⟨c,fun m x => decide (∃ u,c u=m ∧ R u x=some true),?_⟩
    intro u x b hu; cases b
    · apply decide_eq_false; rintro ⟨v,hv,e⟩
      exact c.valid (show (graph R).Adj v u from ⟨x,true,e,hu⟩) hv
    · exact decide_eq_true ⟨u,rfl,hu⟩

/-- **Every simple graph occurs as the conflicts of a partial Boolean advice table.**
An input may name an oriented pair of worlds. Only the endpoints of an actual edge
receive prescribed opposite answers on that input; no spurious pair is separated.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1.1, Definition 6.9, machines taking advice, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the shared-advice
setting. Proved here. -/
theorem realizes {V : Type*} (G : SimpleGraph V) : ∃ R : V → (V × V) → Option Bool,graph R=G := by
  classical
  let R (u : V) (p : V × V) : Option Bool := if G.Adj p.1 p.2 then
    if u=p.1 then some true else if u=p.2 then some false else none else none
  refine ⟨R,?_⟩; ext u v; constructor
  · rintro ⟨⟨a,b⟩,c,h,j⟩; by_cases e : G.Adj a b
    · have rev := e.symm; cases c <;> simp [R,e] at h j <;> grind
    · simp [R,e] at h
  · intro e; have ne := e.ne; exact ⟨(u,v),true,by simp [R,e],by simp [R,e,Ne.symm ne]⟩

/-- **With total promises the minimum advice size is the number of distinct full rows.**
Partial tables need graph coloring, but with total rows two worlds can share a message
precisely when all their verdicts agree.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1.1, Definition 6.9, machines taking advice, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses total verdicts on each
input length. Proved here. -/
theorem total {V X : Type*} [Fintype V] [DecidableEq (X → Bool)] (row : V → X → Bool) (k : Nat) :
    Fits (fun u x => some (row u x)) k ↔ (univ.image row).card≤k := by
  classical
  constructor
  · rintro ⟨c,d,h⟩; have sub : univ.image row ⊆ univ.image d := by
      intro f m; obtain ⟨u,_,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨c u,mem_univ _,funext fun x => h _ _ _ rfl⟩
    apply (card_le_card sub).trans
    simpa using (card_image_le (s:=(univ : Finset (Fin k))) (f:=d))
  · intro le; let S := univ.image row
    obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le (α:=S) (β:=Fin k) (by simpa [S] using le)
    apply (colors ..).2
    refine ⟨SimpleGraph.Coloring.mk (fun u => c ⟨row u,mem_image_of_mem row (mem_univ u)⟩) ?_⟩
    rintro u v ⟨x,b,h,j⟩ eq; have same := congrArg (fun z : S => z.val x) (c.injective eq)
    cases b <;> simp_all

end PromiseAdvice
