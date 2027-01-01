# Finite intersections of a rational section with zero, one and infinity

Let $K$ be a number field of degree $n=[K:\mathbb Q]$, with ring of
integers $R=\mathcal O_K$. Use homogeneous coordinates $[U:V]$ on the
projective line over $R$. Let $p,q$ be coprime integers with $0<p<q$.
Write $S$ for the image of the section $[p:q]$ and $S_0,S_1,S_\infty$
for those of $[0:1],[1:1],[1:0]$, respectively.

For $T$ one of these three sections, set

$$
I(S,T)=\sum_{x\in S\cap T}
\operatorname{length}_{\mathcal O_x}\bigl(\mathcal O_x/(f_x,g_x)\bigr)
\log\#\kappa(x),
$$

where the sum is over closed points, $\mathcal O_x$ is the local ring
of the projective line at $x$, $\kappa(x)$ its residue field, and $f_x,g_x$
are local equations of $S,T$. An empty sum is zero. Only finite places
enter this pairing, and logarithms are natural.

The three normalized intersections are

$$
\frac{1}{n}\bigl(I(S,S_0),I(S,S_1),I(S,S_\infty)\bigr)
=\bigl(\log p,\log(q-p),\log q\bigr).
$$

In particular, their sum is at most $3\log q$.

## Depends on

- [Ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Projective space over a ring](../../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/relative-polynomial-projectivity/projective-space.md)
- [Length of a module](../../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Proof depends on

- [The absolute norm of a principal ideal](../../../../RingTheory/dedekind-domains/ideal-absolute-norm-principal.md)
- [Module length from a composition series](../../../../RingTheory/local-rings/length-of-modules/module-length-from-a-composition-series.md)

## Expansion

Check the normalization of the horizontal term against the source. Separate
restriction of the three divisors to the section from the conversion of
local lengths to a logarithmic norm.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*,
  Algebra & Number Theory 8 (2014), 89–140, doi:10.2140/ant.2014.8.89,
  proof of Theorem 4.5.1, p. 121, for the setting of the finite contribution.
  The three intersection values and their sum bound are derived here.
