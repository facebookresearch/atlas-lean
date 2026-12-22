# Convergence for symmetric unidirectional rings is undecidable

Consider a deterministic, self-disabling symmetric unidirectional ring protocol with constant space per process, and a binary relation $q$ on its value set. It is undecidable whether the protocol converges to the conjunctive predicate $Q$ specified by $q$. Convergence means that for every finite ring size $N>1$, every computation from every state visits $Q_N$, with no fairness assumption. This is $\mathrm{true}\leadsto Q$, not a requirement that $Q_N$ be closed under steps.

For this page the input is a natural number with binary expansion consisting of $M$ ones, a zero, then the membership bits of the action table and of $q$ in increasing lexicographic order within each table. One denotes membership. Their lengths are $M^3$ and $M^2$, where $M$ is the positive size of the value set and varies between inputs. Only valid instances are considered.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [The leads-to property on symmetric rings](leads-to-property.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Livelock freedom for symmetric unidirectional rings is undecidable](livelock-freedom-undecidable.md)

## Expansion

Klinkhamer takes the states with no enabled process as the target. Keep the action table $A$ on the value set $D$ and append the table of pairs $(a,b)\in D^2$ for which no $c\in D$ satisfies $(a,b,c)\in A$. This defines $q$ so that $Q_N$ holds exactly at deadlocks.

For each $N>1$, a directed cycle in the finite transition graph can be repeated forever without visiting a deadlock. Conversely, without a cycle no run can repeat a state, so every maximal run ends at a deadlock. Thus convergence to this target for all sizes is equivalent to livelock freedom for all sizes. No closure test is needed.

An expansion should separate the computation of the target table from the finite graph criterion.

## Sources

- Alex Peter Klinkhamer, [*On the Limits and Practice of Automatically Designing Self-Stabilization*](https://pages.mtu.edu/~aebnenas/files/apk-diss.pdf#page=116), PhD dissertation, Michigan Technological University, 2016, §7.4.1, p. 98 (target in the reduction before Corollary 7.4.2), Definition 7.1.1, p. 86 (enabled pairs), §2.1.3 and Definition 2.2.2, pp. 10–11 (maximal runs and convergence), Theorem 2.3.1, pp. 18–19 (cycles without fairness).
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=98), FMCAD 2019, pp. 78–86, Theorem II.13 and the proof of Theorem III.2, p. 81 (convergence for the stated class, credited there to Klinkhamer and Ebnenasir); §I, p. 78 and Definition II.5, p. 80 (convergence versus closure).
