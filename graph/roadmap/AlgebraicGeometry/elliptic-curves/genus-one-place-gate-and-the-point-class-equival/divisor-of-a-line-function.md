# The divisor of a line function on an elliptic curve

On an elliptic curve in Weierstrass form over an algebraically closed field, the line through $P$ and $Q$ has divisor $(P)+(Q)+(-(P+Q))-3(O)$, so the function $G_{P,Q}=L_{P,Q}/L_{P+Q,-(P+Q)}$ has divisor $(P)+(Q)-(P+Q)-(O)$ and $(P)+(Q)\sim(P+Q)+(O)$.

Let $K$ be an algebraically closed field and $E$ an elliptic curve over $K$ in Weierstrass form, with distinguished point $O=(0:1:0)$ and the chord-and-tangent group law on $E(K)$. For $P,Q\in E(K)$ let $L_{P,Q}\in K(E)$ be the function corresponding to the line through $P$ and $Q$, the tangent line to $E$ at $P$ when $P=Q$; for distinct affine points $P=(x_1,y_1)$ and $Q=(x_2,y_2)$ it is

$$
L_{P,Q}=(y-y_1)(x_2-x_1)-(x-x_1)(y_2-y_1).
$$

Let $G_{P,Q}=L_{P,Q}/L_{P+Q,-(P+Q)}$.

**Theorem.** For all $P,Q\in E(K)$,

$$
\operatorname{div}(L_{P,Q})=(P)+(Q)+(-(P+Q))-3(O),\qquad\operatorname{div}(G_{P,Q})=(P)+(Q)-(P+Q)-(O).
$$

In particular the divisors $(P)+(Q)$ and $(P+Q)+(O)$ are linearly equivalent.

## Depends on

- [Divisors on a curve](../../algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../algebraic-curves/divisors-on-curves/place/ord.md)

## Proof depends on

None.

## Expansion

Sutherland's computation: $L_{P,Q}$ vanishes at $P$, $Q$ and $-(P+Q)$, where the line meets $E$ (with multiplicity when these points coincide), and has no other zeros and no poles at affine points, so it has a pole of order $3$ at $O$. The divisor of $G_{P,Q}$ is the difference of the divisors of $L_{P,Q}$ and $L_{P+Q,-(P+Q)}$, the second being $(P+Q)+(-(P+Q))+(O)-3(O)$. A good expansion adds pages for the orders of vanishing of a line function at the points where the line meets the Weierstrass cubic, counted with multiplicity, and for the fact that a principal divisor on a smooth projective curve over an algebraically closed field has degree $0$ (Sutherland, Corollary 23.10).

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Definition 23.16 (p. 6), the computation of $\operatorname{div}L_{P,Q}$ and $\operatorname{div}G_{P,Q}$ and equation (1) (p. 7), stated for an elliptic curve over a perfect field; Corollary 23.10 (p. 4).
