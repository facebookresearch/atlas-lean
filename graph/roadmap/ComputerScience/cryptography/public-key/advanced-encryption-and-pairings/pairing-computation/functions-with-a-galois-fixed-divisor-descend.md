# A function with a Galois-fixed divisor is a constant times a function over the base field

For a curve over a perfect field $k$, a function over the algebraic closure that is fixed by the Galois group is defined over $k$, and a function whose divisor is fixed by the Galois group is a constant times a function defined over $k$; so a Galois-fixed principal divisor is the divisor of a function over $k$.

Let $k$ be a perfect field, $\overline k$ an algebraic closure, $G=\operatorname{Gal}(\overline k/k)$, and $C$ a smooth projective curve over $k$, with function field $k(C)\subseteq\overline k(C)$. The group $G$ acts on $\overline k(C)$ through the coefficients of functions and on divisors on $C$ over $\overline k$ through their points; a divisor is *defined over $k$* if every $\sigma\in G$ maps it to itself.

**Theorem.**

1. If $f\in\overline k(C)$ and $\sigma(f)=f$ for every $\sigma\in G$, then $f\in k(C)$.
2. If $f\in\overline k(C)^\times$ and $\operatorname{div}(f)$ is defined over $k$, then $f=ch$ for some $c\in\overline k^\times$ and $h\in k(C)^\times$. In particular $\operatorname{div}(f)=\operatorname{div}(h)$ is the divisor of a function defined over $k$.

## Depends on

- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/place/ord.md)

## Proof depends on

- [Hilbert's Theorem 90 for Galois extensions](../../../../../FieldTheory/not-yet-classified/infinite-hilbert90-cohomology/subsingleton-continuous-cohomology-one-u.md)

## Expansion

Galbraith's proof of part 2 from part 1: for $\sigma\in G$, $\operatorname{div}(\sigma f)=\sigma(\operatorname{div}f)=\operatorname{div}(f)$, so $\sigma(f)=c(\sigma)f$ for some $c(\sigma)\in\overline k^\times$, because two nonzero functions with the same divisor differ by a nonzero constant. The map $c\colon G\to\overline k^\times$ is a continuous $1$-cocycle, so [Hilbert's Theorem 90](../../../../../FieldTheory/not-yet-classified/infinite-hilbert90-cohomology/subsingleton-continuous-cohomology-one-u.md) gives $\gamma\in\overline k^\times$ with $c(\sigma)=\sigma(\gamma)/\gamma$ for all $\sigma$; then $h=f/\gamma$ is fixed by $G$ and lies in $k(C)$ by part 1. Galbraith derives part 1 from his Remark 5.4.14 (see also Remark 8.4.11). A good expansion adds pages for part 1, for the action of $G$ on functions and divisors with $\operatorname{div}(\sigma f)=\sigma(\operatorname{div}f)$, and for the fact that a function with divisor $0$ on a curve over an algebraically closed field is constant (Sutherland, Corollary 23.10).

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Definition 7.6.6 (a divisor defined over $k$), and Theorem 7.8.3 with its proof, which uses Theorem A.7.2 (Hilbert 90) of the background chapter.
- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Corollary 23.10.
