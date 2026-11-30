# Poncelet's porism for two circles

Let $C$ and $D$ be circles in the Euclidean plane with $D$ inside $C$: the radius of $D$ is positive and $|O_C O_D| + r_D < r_C$. From every point of $C$ there are exactly two lines tangent to $D$, and each meets $C$ in a second point. Call a sequence $Y_0, Y_1, \dots, Y_n$ of points of $C$ a *Poncelet path* if for each $i < n$ the points $Y_i \ne Y_{i+1}$ span a line tangent to $D$, and for each $0 < i < n$ the lines $Y_{i-1} Y_i$ and $Y_i Y_{i+1}$ are the two different tangents from $Y_i$. Let $n \ge 3$. If there is a Poncelet path with $Y_n = Y_0$ whose lines $Y_{n-1} Y_n$ and $Y_0 Y_1$ are the two different tangents from $Y_0$, then every Poncelet path $Y'_0, \dots, Y'_n$ of length $n$ also satisfies $Y'_n = Y'_0$, with $Y'_{n-1} Y'_n$ and $Y'_0 Y'_1$ the two tangents from $Y'_0$.

In words: if one closed $n$-gon is inscribed in $C$ and circumscribed about $D$, then such an $n$-gon closes from every starting point of $C$. For $n = 3$ the condition is Euler's relation $|O_C O_D|^2 = r_C^2 - 2 r_C r_D$, and for $n = 4$ it is [Fuss's relation](../polygons/tangential-and-bicentric-quadrilaterals/fuss-theorem.md). The same holds for any two nondegenerate conics.

## Depends on

None among the pages; Poncelet paths are defined in the statement.

## Proof depends on

None among the pages; the prerequisite still to be stated is named under Expansion.

## Expansion

A sound expansion specifies the following prerequisite and links its statement.

- Orient $C$ and let $T : C \to C$ send a point $Y$ to the second intersection with $C$ of the tangent from $Y$ to $D$ that has $D$ on its left when traversed from $Y$. $T$ is an orientation-preserving homeomorphism of $C$, every Poncelet path is $Y_0, T(Y_0), \dots, T^n(Y_0)$ or $Y_0, T^{-1}(Y_0), \dots, T^{-n}(Y_0)$, and the prerequisite is that $T$ is conjugate to a rotation of the circle, by Jacobi's proof with elliptic functions or by an invariant measure, so that $T^n(Y) = Y$ for one $Y$ implies $T^n = \mathrm{id}$. An alternative route is the elliptic-curve description of the pairs (point of $C$, tangent of $D$ through it).

## Sources

- *Poncelet's closure theorem*, Wikipedia, https://en.wikipedia.org/wiki/Poncelet%27s_closure_theorem, sections "Statement" and "Proof sketch".
- *Bicentric quadrilateral*, Wikipedia, https://en.wikipedia.org/wiki/Bicentric_quadrilateral, section "Fuss's theorem" (the converse of Fuss's theorem as the case $n = 4$).
