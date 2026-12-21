/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
import Mathlib.Tactic

/-! # A disagreement flag for two runs on the same input -/

@[expose] public section
namespace TwinRuns

/-- **Check an explicit list of successor states against the input letters and the final set.**
The initial state is supplied separately. On the empty input the certificate has no
successors and the current state must be final. This model distinguishes state paths,
not different labels for parallel edges with the same endpoints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§§4.1–4.2, nondeterministic paths, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This records one
nondeterministic accepting computation in the lecture's model. -/
def valid {A Q : Type*} (M : NFA A Q) : Q → List A → List Q → Prop
  | q,[],[] => q ∈ M.accept
  | q,a::w,r::s => r ∈ M.step q a ∧ valid M r w s
  | _,_,_ => False

/-- **Simulate a pair of runs and remember any earlier disagreement.**
Start both paths at the single designated state with the flag clear. A step may choose
their successors independently. Once the flag is set it stays set even if the paths meet
again. Both endpoints must be final for this detector to accept.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§§4.1–4.2, nondeterministic paths, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This product
refines existential path semantics to detect two different runs. -/
def detector {A Q : Type*} [DecidableEq Q] (M : NFA A Q) (start : Q) : NFA A (Q × Q × Bool) where
  start := {(start,start,false)}
  accept := {z | z.1 ∈ M.accept ∧ z.2.1 ∈ M.accept ∧ z.2.2=true}
  step z a := {t | t.1 ∈ M.step z.1 a ∧ t.2.1 ∈ M.step z.2.1 a ∧
    t.2.2=(z.2.2 || decide (t.1≠t.2.1))}

/-- **The synchronized detector accepts exactly the ambiguous words.**
Fix a starting state in an epsilon-free NFA and compare complete lists of subsequent
states. From the supplied state $q$ (independent of `M.start`), the detector accepts precisely
when two distinct accepting successor-state lists exist for the same word. Keeping the flag,
rather than testing just the final states for inequality, is essential: two accepting paths
may reconverge before the end of the word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§§4.1–4.2, nondeterministic paths, pp. 1–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text accepts
using one successful run. This recognizes words admitting two unequal accepting runs, without
assuming that the original state space is deterministic. -/
theorem detects {A Q : Type*} [DecidableEq Q] (M : NFA A Q) (q : Q) (w : List A) :
    w ∈ (detector M q).accepts ↔ ∃ u v, valid M q w u ∧ valid M q w v ∧ u≠v := by
  let D := detector M q
  have one (s : Q × Q × Bool) (a : A) (z : List A) :
      a::z ∈ D.acceptsFrom {s} ↔ ∃ t ∈ D.step s a, z ∈ D.acceptsFrom {t} := by
    rw [NFA.cons_mem_acceptsFrom,NFA.stepSet_singleton]; simp only [NFA.mem_acceptsFrom]
    constructor
    · rintro ⟨e,fin,reach⟩; obtain ⟨t,ht,he⟩ := NFA.mem_evalFrom_iff_exists.mp reach
      exact ⟨t,ht,e,fin,he⟩
    · rintro ⟨t,ht,e,fin,he⟩; exact ⟨e,fin,NFA.mem_evalFrom_iff_exists.mpr ⟨t,ht,he⟩⟩
  have spec (z : List A) (i j : Q) (b : Bool) : z ∈ D.acceptsFrom {(i,j,b)} ↔
      ∃ u v, valid M i z u ∧ valid M j z v ∧ (b=true ∨ u≠v) := by
    induction z generalizing i j b with
    | nil =>
      rw [NFA.nil_mem_acceptsFrom]; simp only [Set.mem_singleton_iff,exists_eq_left]
      change (i ∈ M.accept ∧ j ∈ M.accept ∧ b=true) ↔ _
      constructor
      · rintro ⟨a,c,rfl⟩; exact ⟨[],[],a,c,Or.inl rfl⟩
      · rintro ⟨u,v,hu,hv,d⟩; cases u <;> cases v <;> simp_all [valid]
    | cons a z ih =>
      rw [one]; constructor
      · rintro ⟨⟨p,r,f⟩,h,rest⟩; obtain ⟨m,n,e⟩ : p ∈ M.step i a ∧ r ∈ M.step j a ∧
            f=(b || decide (p≠r)) := h
        obtain ⟨u,v,hu,hv,d⟩ := (ih p r f).1 rest
        exact ⟨p::u,r::v,⟨m,hu⟩,⟨n,hv⟩,by grind⟩
      · rintro ⟨u,v,hu,hv,d⟩; cases u <;> cases v <;> simp only [valid] at hu hv
        rename_i p u r v
        refine ⟨(p,r,b || decide (p≠r)),⟨hu.1,hv.1,rfl⟩,(ih ..).2 ⟨u,v,hu.2,hv.2,?_⟩⟩
        grind
  simpa [D,NFA.accepts_eq_acceptsFrom_start,detector] using spec w q q false

end TwinRuns
