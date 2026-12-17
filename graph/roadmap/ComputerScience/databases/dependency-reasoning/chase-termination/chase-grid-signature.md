# Relational signature for the chase computation grid

Let $\Gamma$ be a finite tape alphabet with designated blank $\square$, let $Q$ be a finite nonempty set of states, and let $D$ be a finite set indexing the transitions. Use distinct constants for the tape symbols and states, taking disjoint copies of $\Gamma$ and $Q$ as needed, and two further distinct constants $B$ and $E$ for the beginning and end of the represented tape segment. The relation symbols are pairwise distinct: ternary $T$ and $H$, binary $L$ and $R$, and unary $A_\delta$ and $B_\delta$ for every $\delta\in D$. The atom $T(x,a,y)$ represents a tape edge from $x$ to $y$ labeled by a tape symbol or boundary marker $a$; $H(x,s,y)$ marks that edge as the head position in state $s$. The relations $L$ and $R$ mark left and right vertical links between successive rows. The predicates $A_\delta$ and $B_\delta$ are reserved for observing transition $\delta$.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

None.

## Sources

- Michael Meier, Michael Schmidt and Georg Lausen, "On chase termination beyond stratification", Proceedings of the VLDB Endowment 2(1), 970–981 (2009), doi:10.14778/1687627.1687737; arXiv:0906.4228v2, Section 4.1, Theorem 8, proof sketch, signature preceding item 1 and boundary notation in item 3.
