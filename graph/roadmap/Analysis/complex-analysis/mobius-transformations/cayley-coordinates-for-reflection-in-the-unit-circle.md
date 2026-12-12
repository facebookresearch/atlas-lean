# Cayley coordinates for reflection in the unit circle

On the extended complex plane let $J(z)=1/\bar z$, with $J(0)=\infty$ and $J(\infty)=0$. For $|a|=1$ choose the Cayley coordinate

$$T_a(z)=i\frac{a+z}{a-z},\qquad T_a^{-1}(w)=a\frac{w-i}{w+i}.$$

In this coordinate $J$ becomes ordinary conjugation: $T_a(J(z))=\overline{T_a(z)}$, with conjugation fixing infinity. Away from $a$ the circle becomes the real axis and the inside of the circle becomes the upper half-plane.

Let $p$ lie on the unit circle, let $U\subseteq\mathbb C\setminus\{0\}$ be a $J$-invariant open neighborhood of $p$, and suppose $f:U\cap\overline{\mathbb D}\to\mathbb C$ is continuous, holomorphic on $U\cap\mathbb D$, and has modulus one on $U\cap\partial\mathbb D$. Choose $a,b\in\partial\mathbb D$ independently with $a\ne p$ and $b\ne f(p)$. In these coordinates put $G=T_b\circ f\circ T_a^{-1}$ on the given side. For exterior $z$ sufficiently near $p$, undoing real-axis reflection gives $T_b^{-1}(\overline{G(\overline{T_a(z)})})=J(f(J(z)))$. The right-hand side is independent of both chart choices.

## Depends on

- [Linear fractional and Möbius transformations](linear-fractional-transformation.md): the coordinates are linear fractional maps with nonzero determinant.
- [Extended complex plane](extended-complex-plane.md): the inversion and the chart identities include their values at zero, the chart pole and infinity.
- [Open unit disc](../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the inside is the open unit disc; a boundary value on its circle is fixed by $J$.
- [Real axis](../cauchy-theory/removable-lines-for-holomorphic-functions/real-axis.md): real-axis reflection in the coordinate plane is complex conjugation.
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) and [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): the inner-side function is holomorphic and extends continuously to the boundary arc.

## Proof depends on

- [Inverse of a Möbius transformation](inverse-of-a-mobius-transformation.md): solving $w=T_a(z)$ gives the indicated inverse. For finite $z\ne a$, multiplying numerator and denominator by $\bar a-\bar z$ gives $\operatorname{Im}T_a(z)=(1-|z|^2)/|a-z|^2$. Thus the two open sides have opposite signs, and the circle except $a$ maps bijectively to the real line.
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md): for $z\ne0,a,\infty$, substitution gives $T_a(1/\bar z)=i(a\bar z+1)/(a\bar z-1)=\overline{T_a(z)}$, since $\bar a=1/a$. At the remaining points $T_a(a)=\infty$, $T_a(0)=i$, and $T_a(\infty)=-i$, so the identity still holds.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): near $p$ the two coordinate maps and their inverses are holomorphic after avoiding the chart poles. Continuity of the original data keeps its values away from $b$ near $p$. On the real interval $G$ is real. The reflected value in coordinates is $\overline{G(\overline{T_a(z)})}$; applying $T_b^{-1}$ and using the conjugation identity first for $a$, then for $b$, gives $J(f(J(z)))$. This identifies the local formulas without assuming that the whole range of $f$ lies in one finite chart. The cancellation is also a pointwise identity wherever $f(J(z))$ is defined if the charts are evaluated on the sphere: $f(J(z))=0$ gives $T_b^{-1}(-i)=\infty$, while $f(J(z))=b$ gives $T_b^{-1}(\infty)=b$.

## Related topics

- [A Möbius map from the unit disk onto the upper half-plane](../geometric-function-theory/bij-on-cayley-ball-upper-half-plane.md): the disc-to-half-plane map there is the choice $a=-1$. Its bijectivity on the disc alone does not identify the two reflection laws.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=222), v1.10 (November 5, 2026), §10.1, Corollary 10.1.4 and the exterior formula, p. 222. The proof is posed as an exercise in Exercise 10.1.1, p. 223, with the Cayley hint. For the two-chart argument see the proof of Corollary 10.1.3, p. 222; for the Cayley map from the upper half-plane to the disc see Example 1.4.1, p. 24. The rotated inverse charts here spell out the hint. The conjugate-reflection formula on a real interval is given in the proof of Theorem 10.1.1, pp. 220–221.
