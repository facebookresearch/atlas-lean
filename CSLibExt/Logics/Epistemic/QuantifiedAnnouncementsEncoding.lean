/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.QuantifiedAnnouncements
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Encodable.Basic
import Mathlib.Combinatorics.Colex

/-!
# Numeric codes of epistemic and quantified announcement formulas

A decision problem on formulas is posed to machines on natural numbers, so it needs a fixed code
of formulas. This module gives a structural one, for agents of a finite type: each constructor has
its own tag, which `Nat.pair` pairs with the codes of its arguments. Atoms and agents enter through
their `Encodable` codes, and a set of agents through the sum of `2 ^ e` over the codes `e` of its
members. Each of these codes is injective.

## Main definitions

* `Cslib.Epistemic.agentSetCode`: the code of a set of agents.
* `Cslib.Epistemic.Formula.code`: the code of an epistemic formula, with public announcements and
  common knowledge.
* `Cslib.Epistemic.QuantifiedAnnouncements.Formula.code`: the code of a formula of APAL, GAL or
  CAL.

## Main results

* `Cslib.Epistemic.agentSetCode_injective`, `Cslib.Epistemic.Formula.code_injective` and
  `Cslib.Epistemic.QuantifiedAnnouncements.Formula.code_injective`: distinct objects have distinct
  codes.

## Implementation notes

The codes are `noncomputable` only because Lean cannot decide membership in an arbitrary `Set` of
agents; over a finite type of agents a set of agents is finite, and its code is the sum above.
-/

@[expose] public section

namespace Cslib.Epistemic

variable {Atom Agent : Type*}

/-- **Code of a set of agents.** Let the agents form a finite type, each agent $a$ having the code
$e(a) \in \mathbb{N}$ of its `Encodable` instance. The code of a set $G$ of agents is
$\sum_{a \in G} 2^{e(a)}$. -/
noncomputable def agentSetCode [Finite Agent] [Encodable Agent] (G : Set Agent) : ℕ :=
  ∑ a ∈ G.toFinite.toFinset, 2 ^ Encodable.encode a

theorem agentSetCode_coe [Finite Agent] [Encodable Agent] (s : Finset Agent) :
    agentSetCode (s : Set Agent) = ∑ a ∈ s, 2 ^ Encodable.encode a := by
  rw [agentSetCode, Finset.finite_toSet_toFinset]

theorem agentSetCode_injective [Finite Agent] [Encodable Agent] :
    Function.Injective (agentSetCode (Agent := Agent)) := by
  intro G H h
  let e : Agent ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  have hsum (S : Set Agent) :
      agentSetCode S = ∑ i ∈ S.toFinite.toFinset.map e, 2 ^ i := by
    rw [agentSetCode, Finset.sum_map]
    rfl
  rw [hsum, hsum] at h
  exact Set.Finite.toFinset_inj.mp (Finset.map_injective e (Finset.geomSum_injective le_rfl h))

/-- **Code of an epistemic formula.** Let atoms and agents have the codes
$e(p), e(i) \in \mathbb{N}$ of their `Encodable` instances, the agents forming a finite type; let
$\langle a, b \rangle$ be Mathlib's pairing of natural numbers (`Nat.pair`), equal to $b^2 + a$ if
$a < b$ and to $a^2 + a + b$ otherwise; and let $g(G)$ be the code of a set $G$ of agents
(`agentSetCode`). The code $c(\varphi)$ of an epistemic formula $\varphi$ is defined by recursion
on $\varphi$:
$c(p) = \langle 0, e(p) \rangle$, $c(\bot) = \langle 1, 0 \rangle$,
$c(\varphi \to \psi) = \langle 2, \langle c(\varphi), c(\psi) \rangle \rangle$,
$c(K_i \varphi) = \langle 3, \langle e(i), c(\varphi) \rangle \rangle$,
$c(C_G \varphi) = \langle 4, \langle g(G), c(\varphi) \rangle \rangle$ and
$c([!\varphi]\psi) = \langle 5, \langle c(\varphi), c(\psi) \rangle \rangle$. -/
noncomputable def Formula.code [Encodable Atom] [Finite Agent] [Encodable Agent] :
    Formula Atom Agent → ℕ
  | .atom p => Nat.pair 0 (Encodable.encode p)
  | .bot => Nat.pair 1 0
  | .imp φ ψ => Nat.pair 2 (Nat.pair φ.code ψ.code)
  | .know i φ => Nat.pair 3 (Nat.pair (Encodable.encode i) φ.code)
  | .common G φ => Nat.pair 4 (Nat.pair (agentSetCode G) φ.code)
  | .announce φ ψ => Nat.pair 5 (Nat.pair φ.code ψ.code)

theorem Formula.code_injective [Encodable Atom] [Finite Agent] [Encodable Agent] :
    Function.Injective (Formula.code (Atom := Atom) (Agent := Agent)) := by
  intro φ
  induction φ <;> intro ψ h <;> cases ψ <;>
    simp only [Formula.code, Nat.pair_eq_pair, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, false_and, true_and] at h
  case atom.atom => rw [Encodable.encode_injective h]
  case bot.bot => rfl
  case imp.imp _ _ ih₁ ih₂ _ _ => rw [ih₁ h.1, ih₂ h.2]
  case know.know _ _ ih _ _ => rw [Encodable.encode_injective h.1, ih h.2]
  case common.common _ _ ih _ _ => rw [agentSetCode_injective h.1, ih h.2]
  case announce.announce _ _ ih₁ ih₂ _ _ => rw [ih₁ h.1, ih₂ h.2]

namespace QuantifiedAnnouncements

variable {kind : Kind}

/-- **Code of a quantified announcement formula.** Let atoms and agents have the codes
$e(p), e(a) \in \mathbb{N}$ of their `Encodable` instances, the agents forming a finite type; let
$\langle a, b \rangle$ be Mathlib's pairing of natural numbers (`Nat.pair`), equal to $b^2 + a$ if
$a < b$ and to $a^2 + a + b$ otherwise; let $g(G)$ be the code of a set $G$ of agents
(`agentSetCode`); and let $c_0$ be the code of epistemic formulas (`Cslib.Epistemic.Formula.code`).
The code $c(\varphi)$ of a formula $\varphi$ of APAL, GAL or CAL is defined by recursion on
$\varphi$: an embedded epistemic formula $\varphi$, free of announcements and common knowledge, has
code $\langle 0, c_0(\varphi) \rangle$; $c(\neg\varphi) = \langle 1, c(\varphi) \rangle$;
$c(\varphi \land \psi) = \langle 2, \langle c(\varphi), c(\psi) \rangle \rangle$;
$c(K_a \varphi) = \langle 3, \langle e(a), c(\varphi) \rangle \rangle$; the announcement
$[\psi]\varphi$ of $\psi$ followed by $\varphi$ has code
$\langle 4, \langle c(\psi), c(\varphi) \rangle \rangle$; the arbitrary announcement
$\Box\varphi$ has code $\langle 5, c(\varphi) \rangle$; the group announcement $[G]\varphi$ has
code $\langle 6, \langle g(G), c(\varphi) \rangle \rangle$; and the coalition announcement
$[\langle G \rangle]\varphi$ has code $\langle 7, \langle g(G), c(\varphi) \rangle \rangle$. -/
noncomputable def Formula.code [Encodable Atom] [Finite Agent] [Encodable Agent] :
    Formula Atom Agent kind → ℕ
  | .static φ => Nat.pair 0 φ.val.code
  | .neg φ => Nat.pair 1 φ.code
  | .and φ ψ => Nat.pair 2 (Nat.pair φ.code ψ.code)
  | .know a φ => Nat.pair 3 (Nat.pair (Encodable.encode a) φ.code)
  | .announce ψ φ => Nat.pair 4 (Nat.pair ψ.code φ.code)
  | .arbitrary _ φ => Nat.pair 5 φ.code
  | .group _ G φ => Nat.pair 6 (Nat.pair (agentSetCode G) φ.code)
  | .coalition _ G φ => Nat.pair 7 (Nat.pair (agentSetCode G) φ.code)

theorem Formula.code_injective [Encodable Atom] [Finite Agent] [Encodable Agent] :
    Function.Injective (Formula.code (Atom := Atom) (Agent := Agent) (kind := kind)) := by
  intro φ
  induction φ <;> intro ψ h <;> cases ψ <;>
    simp only [Formula.code, Nat.pair_eq_pair, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, false_and, true_and] at h
  case static.static => rw [Subtype.ext (Epistemic.Formula.code_injective h)]
  case neg.neg _ ih _ => rw [ih h]
  case and.and _ _ ih₁ ih₂ _ _ => rw [ih₁ h.1, ih₂ h.2]
  case know.know _ _ ih _ _ => rw [Encodable.encode_injective h.1, ih h.2]
  case announce.announce _ _ ih₁ ih₂ _ _ => rw [ih₁ h.1, ih₂ h.2]
  case arbitrary.arbitrary _ ih _ _ => rw [ih h]
  case group.group _ _ ih _ _ _ => rw [agentSetCode_injective h.1, ih h.2]
  case coalition.coalition _ _ ih _ _ _ => rw [agentSetCode_injective h.1, ih h.2]

end QuantifiedAnnouncements

end Cslib.Epistemic
