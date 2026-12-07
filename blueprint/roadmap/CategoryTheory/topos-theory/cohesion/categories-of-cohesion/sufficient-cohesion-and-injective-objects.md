# Sufficient cohesion and injective objects

Let $\mathcal E$ be an elementary topos that is a category of cohesion over a cartesian
closed extensive category $\mathcal S$, with the full cohesion axioms, including
Continuity and the Nullstellensatz. Then the following are equivalent:

1. $\mathcal E$ is sufficiently cohesive;
2. its subobject classifier $\Omega_{\mathcal E}$ is connected;
3. every injective object of $\mathcal E$ is connected.

Connected means $p_!X\cong1_{\mathcal S}$. Injectivity is in $\mathcal E$: every
$m:A\hookrightarrow B$ and $f:A\to Q$ admit $g:B\to Q$ with $gm=f$ when $Q$ is
injective. The base $\mathcal S$ need not be a topos; the hypotheses belong to full
Lawvere cohesion, not merely Menni pre-cohesion.

## Depends on

- [Category of cohesion](category-of-cohesion.md)
- [Sufficiently cohesive category](sufficient-cohesion.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, TAC 19 (2007), 41–49,
  Proposition 4 and its proof, p. 47.
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §IV.10, for injective objects.
