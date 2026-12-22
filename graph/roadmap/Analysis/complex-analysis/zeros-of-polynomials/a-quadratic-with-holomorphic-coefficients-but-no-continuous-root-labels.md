# A quadratic with holomorphic coefficients but no continuous root labels

Consider $P_z(w)=w^2-z$ with parameter $z\in\mathbb C$. List its two roots, counted with multiplicity, as $a(z)$ and $b(z)$. At $z=0$ both are zero. At every other parameter they are opposite square roots of $z$. There is no labeling for which $a$ is continuous on the whole parameter plane, and the same holds for $b$.

Nevertheless the two coefficient functions obtained from these labels are holomorphic: regardless of the labeling, $-a(z)-b(z)=0$ and $a(z)b(z)=-z$.

## Depends on

- [Is Weierstrass Polynomial](../several-complex-variables/weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the displayed polynomial is monic in $w$ and its lower coefficients vanish at the parameter origin.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): a continuous label would be a single continuous function of the parameter, with its value a root in each fiber.
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy of the coefficient functions concerns the parameter $z$, not the root variable $w$.

## Proof depends on

- [Multiplication in polar form](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): write $z=re^{it}$ with $r>0$. Squaring $\sqrt r e^{it/2}$ gives $z$, and factoring $w^2-z$ gives the opposite pair. Their sum and product yield the stated coefficients.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): independent verification: for a proposed continuous label $a$, the function $t\mapsto a(e^{it})e^{-it/2}$ has square $1$ on $[0,2\pi]$. Its values are real, so the intermediate value theorem forces it to be constant. Its endpoint values are opposites, since the parameter returns to $1$ but $e^{-it/2}$ changes sign.

## Related topics

- [Roots of a polynomial depend continuously on its coefficients](roots-of-a-polynomial-depend-continuously-on-its-coefficients.md): continuity of the roots as a collection, expressed by counts in small discs, is not the existence of globally continuous labels.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=172), v4.5 (December 9, 2026), §6.2, Example 6.2.4 and Figure 6.3, printed p. 172. The example states both the failure of a continuous choice and the holomorphic symmetric coefficients. The sign change around the circle is an independent verification.
