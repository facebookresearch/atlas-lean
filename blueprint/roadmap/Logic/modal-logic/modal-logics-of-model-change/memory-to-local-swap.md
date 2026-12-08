# Memory satisfiability reduces to local swap satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle sw\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. The distinct markers $s,sw$
are chosen not to occur in the input formula. There is no normal form assumption on the input.

The translation uses two fresh letters, $s$ for the spy and $sw$ for switch worlds. An
unremembered world has an outgoing edge to its switch world. The remember simulation
traverses and reverses that edge and then follows the reversed edge back. The test for known
is $\neg\Diamond sw$; the already remembered branch needs no reversal.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../kripke-semantics/kripke-model.md)

## Proof depends on

- [Reverse rel](reverse-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

State the structural constraints that give a unique switch successor and prevent worlds from sharing a switch, and link the induction invariant for the changed relation in Theorem 5.3.2.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): §5.3, Definition 5.3.1 and Theorems 5.3.2–5.3.3, pp. 61–63.
