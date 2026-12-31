# Miller functions

For a point $P$ on an elliptic curve and an integer $n$, the Miller function $f_{n,P}$ is the function with divisor $n(P)-([n]P)-(n-1)(O)$ whose expansion at $O$ in the uniformizer $x/y$ has leading coefficient $1$; Tate and Weil pairings are computed from values of such functions at divisors.

Let $E$ be an elliptic curve over a field $k$ given by a Weierstrass equation, with point at infinity $O$, and fix the uniformizer $t=x/y$ at $O$. A nonzero function $g\in k(E)^\times$ is *normalized* if the leading coefficient of its Laurent expansion in $t$ at $O$ is $1$. For $P\in E(k)$ and $n\in\mathbb{Z}$, the *Miller function* $f_{n,P}$ is the normalized function with

$$
\operatorname{div}(f_{n,P})=n(P)-([n]P)-(n-1)(O).
$$

The divisor has degree $0$ and its points sum to $O$ in $E$, so such a function exists, and normalization makes it unique. In particular $f_{0,P}=f_{1,P}=1$, $f_{n,O}=1$ for all $n$, and if $[n]P=O$ then $\operatorname{div}(f_{n,P})=n(P)-n(O)$.

**Line functions.** For $A,B\in E(k)$ let $G_{A,B}$ be the normalized function with $\operatorname{div}(G_{A,B})=(A)+(B)-(A+B)-(O)$. Explicitly: $G_{A,B}=1$ if $A=O$ or $B=O$; if $A,B$ are affine with $A+B=O$ (including $A=B$ of order $2$), then $G_{A,B}=x-x(A)$; otherwise $G_{A,B}=l/v$, where $l=y-\lambda x-\nu$ is the line through $A$ and $B$ (the tangent at $A$ if $A=B$) and $v=x-x(A+B)$. With these, $f_{n+1,P}=f_{n,P}\,G_{P,[n]P}$ and $f_{-n,P}=\bigl(f_{n,P}\,G_{[n]P,-[n]P}\bigr)^{-1}$ for $n\ge0$.

## Depends on


- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Orders of vanishing and principal divisors](orders-of-vanishing-and-principal-divisors.md)
- [`z` is a uniformizer at infinity](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/invariant-differential-at-infinity-proof/irreducible-z-at-infinity.md): $z=X/Y$ on that page is $t=x/y$ here.

## Proof depends on


- [Divisor of a vertical line on a Weierstrass curve](elliptic-vertical-line-divisor.md)
- [`x z² = u`](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/invariant-differential-at-infinity-proof/algebra-map-affine-x-mul-z-at-infinity-p.md): with $z=t$, this is $t^2x=u$.
- [`y z³ = u`](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/invariant-differential-at-infinity-proof/algebra-map-affine-y-mul-z-at-infinity-p.md): with $z=t$, this is $t^3y=u$, for the same $u$.
- [The unit `u` takes the value `1` at the point at infinity](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/invariant-differential-at-infinity-proof/eval-at-infinity-unit-at-infinity.md): so $x$ and $y$ have the leading terms $t^{-2}$ and $t^{-3}$ at $O$.

## Expansion

Identify the coordinate involution $\iota(C)=(c,-d-a_1c-a_3)$ for $C=(c,d)$ with the group inverse $-C$ (Galbraith, version 2.0, Section 9.1, p. 165) to express the vertical-line divisor in group notation. For affine $A,B$ with $A+B\ne O$, prove that the nonvertical secant, or tangent when $A=B$, gives $\operatorname{div}(l)=(A)+(B)+(-(A+B))-3(O)$, counting repeated intersections with multiplicity. Subtract the vertical divisor for $v=x-x(A+B)$ to obtain the divisor of $l/v$. Use the leading terms of $x$ and $y$ in $t=x/y$ to check that $l$, $v$, and $l/v$ each have leading coefficient $1$. Verify the separate formulas for $G_{A,B}$ when either point equals $O$ and when both are affine with $A+B=O$, including the vertical tangent at an affine point of order two.

Justify both the forward and negative-index recursions by comparing divisors and using uniqueness after normalization. Starting from $f_{0,P}=1$, show that these recursions construct all $f_{n,P}$ over $k$ without using Abel–Jacobi.

The Abel–Jacobi criterion over $\bar{k}$ remains a prerequisite: a degree-zero divisor $\sum_X n_X(X)$ is principal if and only if $\sum_X[n_X]X=O$. The descent step must also specify the field hypotheses under which a Galois-fixed geometric principal divisor is the divisor of a function in $k(E)^\times$.

## Sources


- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Definition 26.3.4.
- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Definition 23.16, Theorem 23.17, the normalization before Definition 23.19, Definition 23.23 and Lemma 23.24(i).
- V. S. Miller, "Short programs for functions on curves", unpublished manuscript, IBM Thomas J. Watson Research Center, 1986, <https://crypto.stanford.edu/miller/miller.pdf>.
- V. S. Miller, "The Weil pairing, and its efficient calculation", *Journal of Cryptology* 17(4):235–261, 2004, doi:10.1007/s00145-004-0315-8, Section 4.1: Definitions 4–6, Proposition 2 and Lemmas 1–2 (normalized line functions and the functions $f_{n,P}$ for all integers $n$, normalized with respect to the uniformizer fixed there).
- S. D. Galbraith, Mathematics of Public Key Cryptography, Cambridge University Press (2012), doi:10.1017/CBO9781139012843; author’s version 2.0 (October 31, 2018), Section 9.1 (group law), p. 165.
- S. D. Galbraith, Mathematics of Public Key Cryptography, Cambridge University Press (2012), doi:10.1017/CBO9781139012843; author’s version 2.0 (October 31, 2018), Example 7.3.4, equation (7.6) and its factorization, p. 130, for the uniformizer $x/y$ and the leading terms of $x$ and $y$ at $O$.
