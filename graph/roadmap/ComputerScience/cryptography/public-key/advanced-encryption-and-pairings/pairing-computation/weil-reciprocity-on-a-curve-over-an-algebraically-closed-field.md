# Weil reciprocity on a curve over an algebraically closed field

For nonzero functions $f,g$ on a smooth projective curve over an algebraically closed field, of any characteristic, whose divisors have disjoint supports, $f(\operatorname{div}g)=g(\operatorname{div}f)$.

Let $K$ be an algebraically closed field and $C$ a smooth projective curve over $K$. For $f\in K(C)^\times$ and a divisor $D=\sum_Xn_X(X)$ on $C$ whose support is disjoint from that of $\operatorname{div}(f)$, write $f(D)=\prod_Xf(X)^{n_X}\in K^\times$.

**Theorem.** If $f,g\in K(C)^\times$ and the supports of $\operatorname{div}(f)$ and $\operatorname{div}(g)$ are disjoint, then

$$
f(\operatorname{div}g)=g(\operatorname{div}f).
$$

## Depends on

- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/place/ord.md)
- [Evaluation of a divisor against a function](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/evaluation-of-curve-divisors/eval.md)

## Proof depends on

- [Rational Weil Reciprocity](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/weil-reciprocity.md)

## Expansion

Galbraith's sketch: the theorem holds on $C=\mathbb{P}^1$, which is [Rational Weil Reciprocity](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/weil-reciprocity.md), and the general case follows by pulling back along a covering $C\to\mathbb{P}^1$. If $g$ is constant both sides are $1$, since $\operatorname{div}g=0$ and $\deg\operatorname{div}f=0$. Otherwise one may take the covering $g\colon C\to\mathbb{P}^1$ itself, with $t$ the coordinate on $\mathbb{P}^1$ and $N\colon K(C)\to K(t)$ the norm of the finite extension $K(C)/K(g)$, which may be inseparable in positive characteristic. A good expansion adds pages for the facts this uses: $\operatorname{div}(Nf)$ is the push-forward $g_*\operatorname{div}(f)$, and $f(g^*D)=(Nf)(D)$ for divisors $D$ on $\mathbb{P}^1$ disjoint from $g_*\operatorname{div}(f)$. Then $f(\operatorname{div}g)=f(g^*((0)-(\infty)))=(Nf)(\operatorname{div}t)=t(\operatorname{div}Nf)=g(\operatorname{div}f)$. In terms of places of a function field, the theorem says that the property [Weil reciprocity at rational places](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/evaluation-at-rational-places/weil-reciprocity.md) holds for every finite extension of $K(t)$, every place of which is rational since $K$ is algebraically closed; the page [Weil reciprocity](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/weil-reciprocity-for-function-fields/weil-reciprocity.md) states this in characteristic zero.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Theorem 26.1.2, for a curve over any field, whose proof sketch refers to the appendix of Chapter IX of Blake, Seroussi and Smart, *Advances in Elliptic Curve Cryptography*, for details.
- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Theorem 23.20 (Section 23.4, over an algebraically closed field).
- P. Bruin, "The Tate pairing for Abelian varieties over finite fields", *Journal de Théorie des Nombres de Bordeaux* 23(2):323–328, 2011, doi:10.5802/jtnb.764; numbering from the author's version, <http://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf>, Section 4, which states it for rational functions on the curve over the algebraic closure of a finite field and refers to Lang, *Abelian Varieties*, Chapter VI, corollary to Theorem 10, for a proof.
