# Rational functions with zero divisor are constant

**Lemma.** Let $C$ be a smooth projective geometrically integral curve over a perfect field $k$. For every nonzero rational function $f\in k(C)^\times$, where $k(C)$ is the function field of $C$,

$$
\operatorname{div}(f)=0 \quad\Longleftrightarrow\quad f\in k^\times.
$$

## Depends on

- [Orders of vanishing and principal divisors](orders-of-vanishing-and-principal-divisors.md)

## Proof depends on

- [Degree of a fiber of a rational function](degree-of-a-fiber-of-a-rational-function.md)

## Expansion

A nonzero constant is a unit at every point and hence has zero divisor. Conversely, if $\operatorname{div}(f)=0$, then $f$ is a local unit everywhere and remains a local unit after extending scalars to an algebraic closure $\bar k$ of $k$. If the resulting function were nonconstant, the fiber-degree formula at $0\in\mathbb P^1(\bar k)$ would give a positive sum of orders of vanishing, contradicting the absence of zeros. Thus the function is a nonzero constant over $\bar k$. Since it is defined over $k$, this constant is fixed by all $k$-automorphisms of $\bar k$, so it belongs to $k^\times$ by perfectness.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23, “Divisors and the Weil pairing,” MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, p. 4 (Corollary 23.10 and Remark 23.11) and p. 5 (kernel of the divisor map following Definition 23.13).
