# Sufficient cohesion when two is injective in the base

Let $\mathcal E$ be an elementary topos made into a category of cohesion relative to a
cartesian closed extensive category $\mathcal S$ by
$p_!\dashv p^*\dashv p_*\dashv p^!$. Assume that $2=1+1$ is injective in $\mathcal S$.

Then $\mathcal E$ is sufficiently cohesive if and only if $p^!(2)$ is connected, i.e.

$$
p_!p^!(2)\cong1.
$$

The injectivity hypothesis on $2$ is in the base $\mathcal S$; it is not assumed for
$\mathcal E$. An object is injective here if every morphism to it from the domain of a
monomorphism extends across that monomorphism.

## Depends on

- [Category of cohesion](category-of-cohesion.md)
- [Sufficiently cohesive category](sufficient-cohesion.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

- [Sufficient cohesion and connectedness of the truth-value object](sufficient-cohesion-of-a-topos.md)
- [A connected strictly bipointed object forces sufficient cohesion](strictly-bipointed-connected-object.md)

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, Theory and Applications of Categories 19 (2007),
  41–49, the Corollary following Proposition 4 and its proof (p. 47).
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §IV.10,
  for injective objects.
