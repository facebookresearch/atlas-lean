/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToManyOrders

/-!
# The Blair core of many-to-many matching

Echenique and Oviedo define blocks and the core of a many-to-many matching market for any profile
of relations between sets of partners. With Blair's relations in place of the agents' preferences,
where an agent is better off with a set `A` of partners than with `D` when it would keep exactly
`A` if `D` were also available, they obtain the Blair core. This file defines the Blair core.

## Main definitions

* `Matching.IsBlairCore`: the Blair core.

## Implementation notes

* The blocks of the Blair core are the helper `Matching.IsBlairBlock`, which follows
  `Matching.IsBlock` with Blair's relations `BlairWeakPref` and `BlairStrictPref` in place of the
  weak and strict preferences.
* Every Blair block is a block (`Matching.IsBlairBlock.isBlock`), so every core matching is in the
  Blair core (`Matching.IsCore.isBlairCore`).
* Public helpers: `Matching.IsBlairBlock`, with these two lemmas.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read),
  Section 3.2, Definitions 3.2 and 3.3 (p. 241), and Section 4.4 (p. 243).
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

namespace Matching

variable {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F)

-- Helper: a Blair block of `μ`, a block of `Matching.IsBlock` with Blair's relations in place of
-- the weak and strict preferences.
@[nolint docBlame]
def IsBlairBlock (μ : Matching W F) (W' : Finset W) (F' : Finset F) (μ' : Matching W F) : Prop :=
  (W'.Nonempty ∨ F'.Nonempty) ∧
    (∀ w ∈ W', μ'.firms w ⊆ F' ∧ BlairWeakPref (m.prefW w) (μ'.firms w) (μ.firms w)) ∧
    (∀ f ∈ F', μ'.workers f ⊆ W' ∧ BlairWeakPref (m.prefF f) (μ'.workers f) (μ.workers f)) ∧
    ((∃ w ∈ W', BlairStrictPref (m.prefW w) (μ'.firms w) (μ.firms w)) ∨
      ∃ f ∈ F', BlairStrictPref (m.prefF f) (μ'.workers f) (μ.workers f))

/-- **The Blair core of many-to-many matching.** Let $W$ be a set of workers and $F$ a set of
firms, where each agent $a$ has a strict preference $P(a)$ over the finite sets of its possible
partners, a strict total order. For an agent $a$ and finite sets $A, D$ of possible partners of
$a$, write $A \succeq^B_a D$ if $A = D$ or $A = \mathrm{Ch}(A \cup D, P(a))$, the most preferred
subset of $A \cup D$, and $A \succ^B_a D$ if moreover $A \ne D$. Let $\mu$ be a matching, giving
every worker $w$ a finite set $\mu(w)$ of firms and every firm $f$ a finite set $\mu(f)$ of
workers, with $f \in \mu(w)$ if and only if $w \in \mu(f)$. A Blair block of $\mu$ is a triple
$\langle W', F', \hat\mu \rangle$ of a finite set $W' \subseteq W$, a finite set $F' \subseteq F$
and a matching $\hat\mu$, with $W' \cup F' \ne \emptyset$, such that every $s \in W' \cup F'$ has
$\hat\mu(s) \subseteq W' \cup F'$ and $\hat\mu(s) \succeq^B_s \mu(s)$, and some
$s \in W' \cup F'$ has $\hat\mu(s) \succ^B_s \mu(s)$. The matching $\mu$ is in the Blair core if
it has no Blair block: the Blair core is the core defined with Blair's relations $\succeq^B_s$ in
place of the agents' preferences.

Source: introduced here, for the Blair core $C(P^B)$ of F. Echenique and J. Oviedo, *A theory of
stability in many-to-many matching markets*, Theoretical Economics 1 (2006), 233–273 (the
published version, open access, the version read), Section 4.4 (p. 243), with the blocks and the
core of Definitions 3.2 and 3.3 (p. 241), which are stated there for finite sets of workers and
firms. -/
def IsBlairCore (μ : Matching W F) : Prop :=
  ∀ (W' : Finset W) (F' : Finset F) (μ' : Matching W F), ¬ μ.IsBlairBlock m W' F' μ'

variable {m}

-- Every Blair block is a block.
theorem IsBlairBlock.isBlock {μ μ' : Matching W F} {W' : Finset W} {F' : Finset F}
    (h : μ.IsBlairBlock m W' F' μ') : μ.IsBlock m W' F' μ' :=
  ⟨h.1, fun w hw => ⟨(h.2.1 w hw).1, weakPref_iff.mp (h.2.1 w hw).2.weakPref⟩,
    fun f hf => ⟨(h.2.2.1 f hf).1, weakPref_iff.mp (h.2.2.1 f hf).2.weakPref⟩,
    h.2.2.2.imp (fun ⟨w, hw, hs⟩ => ⟨w, hw, hs.lt⟩) (fun ⟨f, hf, hs⟩ => ⟨f, hf, hs.lt⟩)⟩

-- Every core matching is in the Blair core.
theorem IsCore.isBlairCore {μ : Matching W F} (h : μ.IsCore m) : μ.IsBlairCore m :=
  fun W' F' μ' hb => h W' F' μ' hb.isBlock

end Matching

end MathlibExt.GameTheory.ManyToManyMatching
