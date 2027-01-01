# Coefficients of a strongly aperiodic supercritical sequence

Let $F(z)=1/(1-G(z))$ be supercritical, and suppose $1+G$ has period $1$ (strong aperiodicity of $G$). Let $\sigma$ be the unique positive solution of $G(\sigma)=1$ inside the convergence disc of $G$. Then $G'(\sigma)>0$, and for some $q\in(0,1)$,

$$[z^n]F(z)=\frac{\sigma^{-n}}{\sigma G'(\sigma)}\bigl(1+O(q^n)\bigr)\qquad(n\to\infty).$$

These are Taylor coefficients, without factorial rescaling.



## Expansion

The pole-location theorem makes $\sigma$ the only zero of $1-G$ on the closed $\sigma$-disc, and it is simple. Take an open neighbourhood of $\sigma$ inside the convergence disc with no other zero, and unite it with the open nonzero locus of $1-G$ in that disc. This union contains the compact closed $\sigma$-disc and hence a closed concentric disc of some radius $R>\sigma$ strictly inside the convergence disc. The larger disc has no other zero, so its boundary is pole-free. The simple pole at the crossing has Laurent coefficient $-1/G'(\sigma)$ in the variable $z-\sigma$; the disc expansion gives the displayed normalisation and $q=\sigma/R$.

## Depends on

- [Supercritical sequence generating function](../../is-supercritical-sequence.md)
- [Span and period of a coefficient support](support-span.md)

## Proof depends on

- [Location and order of the first poles of a supercritical sequence](supercritical-sequence-poles.md)
- [Meromorphic coefficient expansion on a disc](meromorphic-disc-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§V.2.1, p. 293, coefficient normalisation; §V.2.2, Theorem V.1, coefficient clause and its proof, pp. 294–295](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [author errata, p. 294, line −8](https://ac.cs.princeton.edu/errata): the local expansion is at $\sigma$.
