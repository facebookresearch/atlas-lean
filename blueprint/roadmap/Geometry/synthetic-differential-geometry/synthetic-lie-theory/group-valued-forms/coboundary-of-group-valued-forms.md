# Coboundary of group-valued forms

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

For a form $\omega$ with a KL envelope $G\subseteq A$, put $l(g)=g-1$.
For $k\ge2$, $l(d_\cdot\omega)=d_+(l\omega)$.
For degree one,

$$
l(d_\cdot\omega)(x,y,z)=d_+l\omega(x,y,z)+l\omega(x,y)l\omega(y,z)
=\omega(x,y)\omega(y,z)-\omega(x,z).
$$

Equivalently $l(d_\cdot\omega)=d_+l\omega+\tfrac12[l\omega,l\omega]_\cup$
with cup product paired by the algebra commutator.

## Depends on

- [Differential forms with values in a group](group-valued-form.md)
- [Multiplicative coboundary of group-valued forms](multiplicative-coboundary.md)
- [Enveloping KL algebras of groups](../groups-and-their-lie-algebras/enveloping-kl-algebra.md)
- [The simplicial coboundary of cochains](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/coboundary-of-a-form.md)
- [The cup product of combinatorial forms](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/wedge-of-combinatorial-forms.md)

## Proof depends on

- [Normalization in an enveloping KL algebra](kl-envelope-normalization.md)
- [Face factors of higher group-valued forms commute](commuting-face-factors.md)
- [Neighbours of zero in an associative algebra](../groups-and-their-lie-algebras/neighbours-of-zero-in-an-algebra.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §6.2 (‘Differential forms with values in groups’);
  the treatment of coboundary of group-valued forms.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Propositions 6.2.4–6.2.8. These are locators in that beta, not in the printed edition.
