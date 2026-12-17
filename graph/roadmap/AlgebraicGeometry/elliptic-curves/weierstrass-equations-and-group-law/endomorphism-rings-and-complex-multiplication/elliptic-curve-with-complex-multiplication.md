# Elliptic curve with complex multiplication

Let $F$ be a number field, so of characteristic $0$, with algebraic closure $\overline{F}$, and let $E$ be an elliptic
curve over $F$. An endomorphism of $E$ over $\overline{F}$ is an
[isogeny](../../isogenies-and-torsion/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) $E_{\overline{F}} \to E_{\overline{F}}$ over
$\overline{F}$, the zero isogeny and the multiplication-by-$m$ map $[m]$ for every integer $m$ included; write
$\operatorname{End}_{\overline{F}}(E)$ for the set of these endomorphisms. The curve $E$ **has complex multiplication**
when $\operatorname{End}_{\overline{F}}(E) \ne \mathbb{Z}$, that is, when some endomorphism of $E$ over $\overline{F}$ is
not $[m]$ for any integer $m$. Otherwise, when $\operatorname{End}_{\overline{F}}(E) = \mathbb{Z}$, the curve $E$ has no
complex multiplication.

## Remarks

The source's claims beyond the statement above, in paraphrase. By Galbraith's Theorem 9.9.1 (§9.9, p. 182), the
endomorphism ring $\operatorname{End}_k(E)$ of an elliptic curve $E$ over a field $k$ is $\mathbb{Z}$, an order in an
imaginary quadratic field, or an order in a definite quaternion algebra; and, as he notes on the same page, citing
Theorem V.3.1 of his reference [564], the case $\operatorname{End}_k(E) = \mathbb{Z}$ cannot occur when $k$ is finite.

## Depends on

- [Isogeny of elliptic curves](../../isogenies-and-torsion/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the isogenies $E_{\overline{F}} \to E_{\overline{F}}$, the zero isogeny and the maps $[m]$

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Theorem 10.4, p. 113, whose hypothesis is that $E$, an elliptic curve over a number field
  $F$, has no complex multiplication, which Darmon spells out as $\operatorname{End}_{\bar F}(E) = \mathbb{Z}$.
- J. S. Milne, *Elliptic Curves*, BookSurge, 2006; author's copy, <https://www.jmilne.org/math/Books/ectext6.pdf>, cited
  by the page numbers printed there: Chapter IV, §10, p. 163, which takes $E$ to be an elliptic curve over $\mathbb{Q}$,
  with $S$ its set of primes of bad reduction, and p. 164, where the curves with complex multiplication are those with
  $\operatorname{End}(E) \ne \mathbb{Z}$, for which Milne records a proof by Deuring, in the early 1950s, of the
  conjecture discussed there; Aside 9.5, p. 150, where a curve without complex multiplication is one with endomorphism
  ring $\mathbb{Z}$. Milne states the definition for elliptic curves over $\mathbb{Q}$, Darmon for elliptic curves over
  a number field.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and
  corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf)
  (numbering and page numbers of the extended version): Definition 9.6.1 and the sentences after it, p. 172 (the zero
  isogeny is the constant map $E_1 \to E_2$ with value $O_{E_2}$, and $\operatorname{End}_k(E_1)$, the endomorphism ring
  of $E_1$, is the set of isogenies from $E_1$ to itself defined over $k$); Exercise 9.6.7, p. 173, which asks the
  reader to show that $[n]$ is an isogeny; §9.9, p. 182 (the inclusion $\mathbb{Z} \subseteq \operatorname{End}_k(E)$).
