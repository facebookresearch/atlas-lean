# Cohen forcing has the countable chain condition

Work in ZFC. For a set $I$, let $\mathrm{Fn}(I, 2, \aleph_0)$ be the set of finite partial functions
from $I$ to $2 = \{0, 1\}$, ordered by reverse inclusion ($p \le q$ iff $p \supseteq q$), with largest
element the empty function. Two conditions are compatible exactly when their union is a function.
For every ordinal $\lambda$, the forcing notion $\mathrm{Fn}(\lambda \times \omega, 2, \aleph_0)$,
which adds $\lambda$ Cohen reals, has the countable chain condition: every antichain is countable.

## Depends on

- [Countable chain condition](../martin-s-axiom/is-ccc.md)
- [Forcing notions and generic filters](generic-filter.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)

## Expansion

The proof applies the Δ-system lemma for $\aleph_1$ finite sets (Koepke, Theorem 76): every family
$(a_i)_{i < \aleph_1}$ of finite sets has a subfamily indexed by a set of size $\aleph_1$ that forms
a [Δ-system](../../infinitary-combinatorics/is-delta-system.md) with a finite root. That lemma belongs
to infinitary combinatorics and needs its own page, which this page then lists under
`## Proof depends on` before it is marked ready. With it, the domains of $\aleph_1$ distinct
conditions give $\aleph_1$ of them that agree on a common root, and any two of those are compatible.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 8 (Cohen forcing $\mathrm{Fn}(\omega, 2, \aleph_0)$ and its compatibility relation) and
  Section 13, Definition 75, Theorem 76 (Δ-system) and Theorem 77,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
