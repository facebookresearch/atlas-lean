# The Hilbert–Samuel function is eventually polynomial

Let $(R, \mathfrak m)$ be a Noetherian local ring, $I$ an ideal of definition and $M$ a finitely
generated $R$-module. Then the [Hilbert–Samuel function](hilbert-samuel-function.md)
$\chi_{I,M}$ and the Hilbert function $\varphi_{I,M}$ are numerical polynomials: each agrees,
for all $n \gg 0$, with a polynomial in $\mathbb Q[T]$ taking integer values at integers. The
degree of $\chi_{I,M}$ does not depend on the choice of $I$; for $M \ne 0$ it is written
$d(M)$, and $d(0) = -\infty$.

## Proof sketch

The associated graded module $\bigoplus_n I^n M / I^{n+1} M$ is a finitely generated graded
module over $\bigoplus_n I^n / I^{n+1}$, a Noetherian graded ring generated in degree $1$ over the
Artinian local ring $R/I$. Its graded pieces have lengths given by a numerical polynomial, and $\chi_{I,M}$ is the summatory function of $\varphi_{I,M}$. For two
ideals of definition $I, I'$ there is $a$ with $\chi_{I,M}(n) \le \chi_{I',M}(an)$, which
gives independence of the degree.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Noetherian rings; local rings. It also links, under Proof depends on, the results its proof uses that have no page of their own: the comparison $\chi_{I,M}(n) \le \chi_{I',M}(an)$ for two ideals of definition (Stacks Lemma 10.59.4).

## Depends on

- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)

## Proof depends on

- [Hilbert polynomial of a finitely generated graded module](hilbert-polynomial-graded-module.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59 (Noetherian local rings), Proposition 10.59.5,
  Lemma 10.59.7 and Definition 10.59.8, <https://stacks.math.columbia.edu/tag/00K4>.
