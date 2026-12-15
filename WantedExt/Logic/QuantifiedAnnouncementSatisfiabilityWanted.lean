/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.Epistemic.QuantifiedAnnouncementsEncoding

/-!
# Satisfiability of quantified announcement logics

The wanted statement that, with at least two agents, satisfiability is undecidable for each of
APAL, GAL and CAL. Formulas are given to machines by their codes
(`Cslib.Epistemic.QuantifiedAnnouncements.Formula.code`).
-/

@[expose] public section

namespace Cslib.Epistemic.QuantifiedAnnouncements

/-- **Multi-agent quantified announcement satisfiability is undecidable** (Ågotnes, van Ditmarsch
and French). Let the agents form a finite type with at least two elements, coded by any
`Encodable` instance, and let the atoms be the natural numbers $p_0, p_1, p_2, \dots$, the atom
$p_k$ having code $k$. For each of the logics APAL, GAL and CAL (`kind` is `.arbitrary`,
`.group` or `.coalition`), no multi-stack machine decides, given the code of a formula of that
language (`Cslib.Epistemic.QuantifiedAnnouncements.Formula.code`), whether the formula holds at
some world of some epistemic model in which every agent's accessibility relation is an
equivalence (`Cslib.Epistemic.QuantifiedAnnouncements.Satisfiable`): there is no predicate on
$\mathbb{N}$, decidable by a multi-stack machine (`Cslib.Decidability.TM2Decidable`), that holds
at the code of each formula $\varphi$ of that language exactly when $\varphi$ holds at such a
world. The models range over all nonempty types of worlds in the universe of the agents, finite
or infinite, and the predicate may take any value at a number that codes no formula.

For CAL, the coalition clause is Galimullin and Kuijer's (Definition 2.3, p. 263):
$[\langle G \rangle]\varphi$ holds at a world when for every announcement $\psi$ by the agents in
$G$ of what each of them knows there is such an announcement $\psi'$ by the other agents with
$\psi \to \langle \psi \wedge \psi' \rangle \varphi$ true there, where
$\langle \chi \rangle \varphi$ means that $\chi$ is true and $\varphi$ holds after announcing it.
Ågotnes, van Ditmarsch and French print the clause with $[\psi \wedge \psi']\varphi$ in place of
$\psi \to \langle \psi \wedge \psi' \rangle \varphi$ (§2, p. 9). For the set of all agents, each
clause makes the coalition operator equivalent to the group operator of all agents (Galimullin
and Kuijer, p. 263; Ågotnes, van Ditmarsch and French, §2, p. 11), so the two clauses agree
there, and the proof of Ågotnes, van Ditmarsch and French uses no other coalition (§2, p. 11;
the construction in §5, pp. 15 and 30–31).

Sources:
- [T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*
  (corrected manuscript of the article in Studia Logica 104(4), 597–640, 2016: abstract, p. 1,
  Asami's correction; §1, pp. 7–8 and references 4 and 17, prior APAL and GAL proofs and the
  two-agent result; §2, pp. 9 and 11, coalition clause and full coalition; §3, p. 12, co-r.e.
  completeness of quadrant tiling; §5, pp. 15 and 30–31, the construction and its CAL case;
  Theorem 6.4, pp. 40–41)][agotnes2024undecidability]
- [R. Galimullin and L. B. Kuijer, *Satisfiability of arbitrary public announcement logic with
  common knowledge is Σ¹₁-hard* (TARK 2023, EPTCS 379, 260–271: §1, p. 261, lower bound; §2,
  Definition 2.3 and the remark after it, p. 263, coalition clause; §4, Table 1, p. 270,
  axiomatizations)][galimullin2023satisfiability]
- [E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem* (Springer, 1997,
  authors' copy: §3.1.1, Proposition 3.1.3, p. 89, equivalence by König's lemma; equivalence of
  domino systems and edge-coloured tiles after Definition 3.1.2 on the same
  page)][borger1997classical] -/
public theorem_wanted satisfiable_undecidable {Agent : Type*} [Finite Agent] [Nontrivial Agent]
    [Encodable Agent] (kind : Kind) :
    ¬ ∃ accepts : ℕ → Prop, Cslib.Decidability.TM2Decidable accepts ∧
      ∀ φ : Formula ℕ Agent kind, (accepts φ.code ↔ Satisfiable φ)

end Cslib.Epistemic.QuantifiedAnnouncements
