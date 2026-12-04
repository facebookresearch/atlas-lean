# Bounded geometric morphism

A geometric morphism $p:\mathcal E\to\mathcal S$ of elementary toposes is **bounded**
if there exists an object $B\in\mathcal E$ such that for every $X\in\mathcal E$ there
are $I\in\mathcal S$, $U\in\mathcal E$, a monomorphism
$m:U\hookrightarrow p^*I\times B$ and an epimorphism $e:U\twoheadrightarrow X$.
Thus every $X$ is a subquotient of $p^*I\times B$ for some base object $I$, while the
single bound $B$ is fixed independently of $X$.

This is relative boundedness over $\mathcal S$, not the assertion that $\mathcal E$ has
an external set of generators regardless of its base. No local-connectedness, connectedness
or natural-number-object condition is part of the displayed bound property.

## Depends on

- [Geometric morphism](geometric-morphism.md)

## Proof depends on

## Sources

- S. Hazratpour and S. Vickers, *Fibrations of AU-contexts beget fibrations of toposes*,
  TAC 35 (2020), 562–593, §3, p. 565, explicitly recalling the bound and its
  mono/epi span. [Paper](https://tac.mta.ca/tac/volumes/35/16/35-16.pdf).
- P. T. Johnstone, *Sketches of an Elephant*, vol. 1, Oxford University Press, 2002,
  Definition B3.1.7, the boundedness terminology also used in Johnstone's
  *Remarks on punctual local connectedness*, Theorem 3.4.
