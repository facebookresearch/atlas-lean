# Elliptic curve with complex multiplication

Let $F$ be a number field, so of characteristic $0$, with algebraic closure $\overline{F}$, and let $E$ be an elliptic
curve over $F$. An endomorphism of $E$ over $\overline{F}$ is an
[isogeny](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) $E_{\overline{F}} \to E_{\overline{F}}$ over
$\overline{F}$, the zero isogeny and the multiplication-by-$m$ map $[m]$ for every integer $m$ included; write
$\operatorname{End}_{\overline{F}}(E)$ for the set of these endomorphisms. The curve $E$ **has complex multiplication**
when $\operatorname{End}_{\overline{F}}(E) \ne \mathbb{Z}$, that is, when some endomorphism of $E$ over $\overline{F}$ is
not $[m]$ for any integer $m$. Otherwise, when $\operatorname{End}_{\overline{F}}(E) = \mathbb{Z}$, the curve $E$ has no
complex multiplication.

## Remarks

The source's claims beyond the statement above. Galbraith, §9.9, p. 182: "Theorem 9.9.1. Let $E$ be an elliptic curve
over a field $k$. Then $\operatorname{End}_k(E)$ is either $\mathbb{Z}$, an order in an imaginary quadratic field, or an
order in a definite quaternion algebra." and "When $k$ is a finite field then the case
$\operatorname{End}_k(E) = \mathbb{Z}$ is impossible (see Theorem V.3.1 of [564])."

## Depends on

- [Isogeny of elliptic curves](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the isogenies $E_{\overline{F}} \to E_{\overline{F}}$, the zero isogeny and the maps $[m]$

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Theorem 10.4, p. 113 ("Let $E$ be an elliptic curve defined over a number field $F$. Assume
  that $E$ has no complex multiplication, i.e., that $\operatorname{End}_{\bar F}(E) = \mathbb{Z}$.").
- J. S. Milne, *Elliptic Curves*, BookSurge, 2006; author's copy, <https://www.jmilne.org/math/Books/ectext6.pdf>, cited
  by the page numbers printed there: Chapter IV, §10, p. 163 ("Let $E$ be an elliptic curve over $\mathbb{Q}$, and let
  $S$ be the set of primes where $E$ has bad reduction.") and p. 164 ("For curves with complex multiplication, i.e.,
  such that $\operatorname{End}(E) \ne \mathbb{Z}$, the conjecture was proved by Deuring in the early 1950s."); Aside
  9.5, p. 150 ("For a curve without complex multiplication (i.e., with endomorphism ring $\mathbb{Z}$)"). Milne states
  the definition for elliptic curves over $\mathbb{Q}$, Darmon for elliptic curves over a number field.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and
  corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf)
  (numbering and page numbers of the extended version): Definition 9.6.1 and the sentences after it, p. 172 ("The zero
  isogeny is the constant map $\phi \colon E_1 \to E_2$ given by $\phi(P) = O_{E_2}$";
  "Denote by $\operatorname{End}_k(E_1)$ the set of isogenies from $E_1$ to $E_1$ defined over $k$; this is called the
  endomorphism ring of the elliptic curve."); Exercise 9.6.7, p. 173 ("Show that $[n]$ is an isogeny."); §9.9, p. 182
  ("Note that $\mathbb{Z} \subseteq \operatorname{End}_k(E)$").
