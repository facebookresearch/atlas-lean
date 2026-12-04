# Changing a quotient cycle by a boundary preserves the connecting class

Let $0\to A\xrightarrow iB\xrightarrow pQ\to0$ be a degreewise short exact sequence of nonnegative complexes of abelian groups, with chain maps $i,p$. For $n\geq1$, replacing $z$ by $z+dv$, with $v\in Q_{n+1}$, leaves the resulting class in $H_{n-1}(A)$ unchanged.

## Proof sketch

Choose w with p(w)=v. Replace a lift b by b+dw; its image is z+dv and its boundary is db because d²w=0. The same a works; independence from other lift choices follows from the previous lemma.

## Depends on

- [Lifting a quotient cycle and its boundary](quotient-cycle-lifting.md)
- [The lifted boundary is a cycle](lifted-boundary-is-cycle.md)

## Proof depends on

- [Changing a cycle lift changes its boundary by a boundary](connecting-lift-independence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section2.1 pp.116–117, full lifting definition and proof of Theorem2.16; pp.117–118, relative class formula, naturality of pair maps and degree-zero termination.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-homology-connecting-sequence.json).
