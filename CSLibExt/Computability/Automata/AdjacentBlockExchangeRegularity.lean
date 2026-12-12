/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.RegularShuffle
import Mathlib.Tactic

/-! # Internal block transposition with four regular cut constraints -/

@[expose] public section
namespace BlockExchange
open Cslib.Language RegularShuffle

/-- **Exchange two adjacent factors while leaving the surrounding words in place.**
The four guards constrain the prefix, first block, second block and suffix in read order.
Cuts are not marked in the input. A factor may be empty if its guard permits it.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies deterministic evaluation on words. Defined here. -/
def exchange {A : Type*} (L P U V T : Language A) : Language A :=
  {w | ∃ p ∈ P,∃ u ∈ U,∃ v ∈ V,∃ t ∈ T,w=p++u++v++t ∧ p++v++u++t ∈ L}

/-- **Internal block transposition with regular guards preserves regularity.**
For a finite DFA and four regular factor languages, the result is a union indexed by
three boundary states. These are the states after the prefix, the transposed second
block and the transposed first block in the accepting order. The union reads the blocks
in the input order. No bound on their lengths or on the alphabet is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 4, §4.5, pp. 5–6,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lectures give
deterministic and nondeterministic finite automata. Proved here. -/
theorem regular {A Q : Type*} [Finite Q] (M : DFA A Q) (P U V T : Language A)
    (pReg : P.IsRegular) (uReg : U.IsRegular) (vReg : V.IsRegular) (tReg : T.IsRegular) :
    let start := fun a => P ⊓ fromTo M M.start {a}
    let one := fun b c => U ⊓ fromTo M b {c}
    let two := fun a b => V ⊓ fromTo M a {b}
    let finish := fun c => T ⊓ fromTo M c M.accept
    exchange M.accepts P U V T=(⨆ h ∈ (Set.univ : Set (Q × Q × Q)),
      (start h.1*one h.2.1 h.2.2)*(two h.1 h.2.1*finish h.2.2)) ∧
    (exchange M.accepts P U V T).IsRegular := by
  intro start one two finish
  have eq : exchange M.accepts P U V T=⨆ h ∈ (Set.univ : Set (Q × Q × Q)),
      (start h.1*one h.2.1 h.2.2)*(two h.1 h.2.1*finish h.2.2) := by
    ext w; simp only [Language.mem_iSup,Set.mem_univ,iSup_pos,Language.mem_mul]
    constructor
    · rintro ⟨p,pm,u,um,v,vm,t,tm,rfl,ok⟩; let a := M.eval p; let b := M.evalFrom a v
      let c := M.evalFrom b u
      have accept : M.evalFrom c t ∈ M.accept := by
        change M.evalFrom M.start (((p++v)++u)++t) ∈ M.accept at ok
        simpa only [a,b,c,DFA.eval,DFA.evalFrom_of_append] using ok
      exact ⟨(a,b,c),p++u,⟨p,⟨pm,rfl⟩,u,⟨um,rfl⟩,rfl⟩,v++t,
        ⟨v,⟨vm,rfl⟩,t,⟨tm,accept⟩,rfl⟩,by simp [List.append_assoc]⟩
    · rintro ⟨⟨a,b,c⟩,_,⟨p,⟨pm,pa⟩,u,⟨um,uc⟩,rfl⟩,_,⟨v,⟨vm,vb⟩,t,⟨tm,ok⟩,rfl⟩,rfl⟩
      refine ⟨p,pm,u,um,v,vm,t,tm,by simp [List.append_assoc],?_⟩
      change M.evalFrom M.start (((p++v)++u)++t) ∈ M.accept
      change M.evalFrom M.start p=a at pa; change M.evalFrom b u=c at uc
      change M.evalFrom a v=b at vb; simp only [DFA.evalFrom_of_append,pa,vb,uc]; exact ok
  refine ⟨eq,?_⟩; rw [eq]; apply Cslib.Language.IsRegular.iSup; intro h _
  apply Cslib.Language.IsRegular.mul <;> apply Cslib.Language.IsRegular.mul
  · exact pReg.inf (fromTo_isRegular ..)
  · exact uReg.inf (fromTo_isRegular ..)
  · exact vReg.inf (fromTo_isRegular ..)
  · exact tReg.inf (fromTo_isRegular ..)

end BlockExchange
