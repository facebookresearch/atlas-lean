# Convergence for symmetric unidirectional rings is undecidable

Consider a deterministic, self-disabling symmetric unidirectional ring protocol with constant space per process, and a binary relation $q$ on its value set. It is undecidable whether the protocol converges to the conjunctive predicate $Q$ specified by $q$. Convergence means that for every finite ring size $N>1$, every computation from every state visits $Q_N$, with no fairness assumption. This is $\mathrm{true}\leadsto Q$, not a requirement that $Q_N$ be closed under steps.

For this page the input is a natural number with binary expansion consisting of $M$ ones, a zero, then the membership bits of the action table and of $q$ in increasing lexicographic order within each table. One denotes membership. Their lengths are $M^3$ and $M^2$, where $M$ is the positive size of the value set and varies between inputs. Only valid instances are considered.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [The leads-to property on symmetric rings](leads-to-property.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Theorem II.13 is recalled without a proof. An expansion should supply the reduction for convergence alone, including how it specifies the target predicate. Undecidability for a specification that also demands closure is not the statement here.

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=98), FMCAD 2019, pp. 78–86, Theorem II.13 and the proof of Theorem III.2, p. 81 (convergence for the stated class, credited there to Klinkhamer and Ebnenasir); §I, p. 78 and Definition II.5, p. 80 (convergence versus closure).
