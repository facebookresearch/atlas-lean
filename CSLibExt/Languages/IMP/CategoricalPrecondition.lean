/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Languages.IMP.CategoricalHoare
public import MathlibExt.CategoryTheory.Monoidal.PowersetPrecondition

/-!
# IMP liberal preconditions as categorical greatest fixed points

The relational backward transformer agrees with the existing IMP `wlp`.
The guarded while functional is exactly the one-step hidden safety transformer
of the categorical loop body. Thus the generic greatest-safe-invariant theorem
identifies the existing while `wlp` as its greatest fixed point and gives a
coinduction rule for backward reasoning about loops.

This uses the flowchart semantics of Arthan, Martin, Mathiesen and Oliva,
*A General Framework for Sound and Complete Floyd-Hoare Logics*, Section 4.3
and Figure 10, https://arxiv.org/abs/0807.1016. The greatest-fixed-point result
is derived from the existing finite-path and IMP big-step semantics. Assertions
are arbitrary predicates, and the result concerns partial correctness only.
-/

@[expose] public section
namespace Cslib.IMP.CategoricalHoare
open CategoryTheory PowersetVerification

/-- The categorical universal preimage is the existing IMP liberal precondition. -/
theorem liberalPre_commandRel (c : Cmd) (Q : Assertion) :
    liberalPre (commandRel c) {s | Q s} = {s | wlp c Q s} := rfl

/-- Hoare derivability can be checked by inclusion in the categorical precondition. -/
theorem derivable_iff_subset_liberalPre (c : Cmd) (P Q : Assertion) :
    IMP.Derivable P c Q ↔ {s | P s} ⊆ liberalPre (commandRel c) {s | Q s} :=
  (derivable_iff_triple c P Q).trans (map_rel_iff_subset_liberalPre _ _ _)

/-- **Guarded liberal while transformer.** For an IMP guard $b$, a body $c$ and a postcondition $Q$,
this is the monotone transformer $F$ on sets of states, ordered by inclusion, given by
$$F(I) = \{s : (b(s) = \mathrm{false} \Rightarrow Q(s)) \land
  (b(s) = \mathrm{true} \Rightarrow \operatorname{wlp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$, not a numeric indicator.
So a state $s$ lies in $F(I)$ when, if the guard is false at $s$, the postcondition $Q$ holds at
$s$, and, if the guard is true at $s$, every terminating run of the body $c$ from $s$ ends in a
state of $I$. -/
def whileStep (b : BExp) (c : Cmd) (Q : Assertion) : Set State →o Set State where
  toFun I := {s | (b.eval s = false → Q s) ∧ (b.eval s = true → wlp c (fun t => t ∈ I) s)}
  monotone' := by
    intro I J h s hs
    exact ⟨hs.1, fun hb t hc => h (hs.2 hb hc)⟩

/-- **Categorical feedback gives the guarded while step.** For every IMP guard $b$, body $c$ and
postcondition $Q$, the generic hidden-state safety transformer of the categorical loop body of
$\mathrm{while}\ b\ c$ for $Q$ equals the guarded liberal while transformer $F$ (`whileStep`): for
every set of states $I$,
$$F(I) = \{s : (b(s) = \mathrm{false} \Rightarrow Q(s)) \land
  (b(s) = \mathrm{true} \Rightarrow \operatorname{wlp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. If the guard is false, the
state must satisfy $Q$; if the guard is true, every terminating run of the body must end in $I$.
The loop body exits with the unchanged state when $b$ is false and continues through the command
relation of $c$ when $b$ is true. -/
theorem feedbackStep_loopBody (b : BExp) (c : Cmd) (Q : Assertion) :
    feedbackStep (loopBody b c) {s | Q s} = whileStep b c Q := by
  ext I s
  constructor
  · intro h
    constructor
    · intro hb
      exact (tensorOrderIso_inl states states _ s).mp (h ⟨hb, rfl⟩)
    · intro hb t hc
      exact (tensorOrderIso_inr states states _ t).mp (h ⟨hb, hc⟩)
  · intro h t ht
    cases t with
    | inl t =>
      change b.eval s = false ∧ t = s at ht
      obtain ⟨hb, rfl⟩ := ht
      exact (tensorOrderIso_inl states states _ _).mpr (h.1 hb)
    | inr t =>
      exact (tensorOrderIso_inr states states _ t).mpr (h.2 ht.1 ht.2)

/-- The hidden safe states for a while body coincide with its operational liberal precondition. -/
theorem safeInvariant_loopBody (b : BExp) (c : Cmd) (Q : Assertion) :
    safeInvariant (loopBody b c) {s | Q s} = {s | wlp (.while b c) Q s} := by
  ext s
  constructor
  · intro h t ht
    exact h t ((loopBody_path_iff b c (Sum.inr s) t).mpr ht)
  · intro h t ht
    exact h ((loopBody_path_iff b c (Sum.inr s) t).mp ht)

/-- **While liberal preconditions are greatest fixed points.** For any IMP guard $b$, body $c$ and
assertion $Q$, the set of states satisfying $\operatorname{wlp}(\mathrm{while}\ b\ c, Q)$ is the
greatest fixed point, for inclusion, of the guarded liberal while transformer $F$ (`whileStep`),
$$F(I) = \{s : (b(s) = \mathrm{false} \Rightarrow Q(s)) \land
  (b(s) = \mathrm{true} \Rightarrow \operatorname{wlp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. No termination is assumed: the
result concerns partial correctness. -/
theorem wlp_while_eq_gfp (b : BExp) (c : Cmd) (Q : Assertion) :
    {s | wlp (.while b c) Q s} = (whileStep b c Q).gfp := by
  rw [← safeInvariant_loopBody, safeInvariant_eq_gfp, feedbackStep_loopBody]

/-- Post-fixed assertions entail the loop precondition, without a termination premise. -/
theorem while_coinduction (b : BExp) (c : Cmd) (Q : Assertion) (I : Set State)
    (hI : I ⊆ whileStep b c Q I) : I ⊆ {s | wlp (.while b c) Q s} := by
  rw [wlp_while_eq_gfp]
  exact (whileStep b c Q).le_gfp hI

end Cslib.IMP.CategoricalHoare
