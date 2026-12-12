# The Edwards addition law is the group law of an elliptic curve

The explicit map $(x,y)\mapsto\bigl((c+y)/(c-y),\,2c(c+y)/((c-y)x)\bigr)$ carries the Edwards addition law on $x^2+y^2=c^2(1+dx^2y^2)$ to the chord-and-tangent law on the elliptic curve $(1/e)v^2=u^3+(4/e-2)u^2+u$, $e=1-dc^4$.

**Theorem.** Let $k$ be a field with $\operatorname{char}k\ne2$ and $c,d\in k$ nonzero with $dc^4\ne1$; put $e=1-dc^4$ and let $E$ be the elliptic curve $(1/e)v^2=u^3+(4/e-2)u^2+u$. Let $(x_1,y_1),(x_2,y_2)$ be points of $x^2+y^2=c^2(1+dx^2y^2)$ over $k$ with $dx_1x_2y_1y_2\ne\pm1$, and let $(x_3,y_3)$ be their Edwards sum

$$
x_3=\frac{x_1y_2+y_1x_2}{c(1+dx_1x_2y_1y_2)},\qquad y_3=\frac{y_1y_2-x_1x_2}{c(1-dx_1x_2y_1y_2)} .
$$

For $i\in\{1,2,3\}$ let $P_i=\infty$ if $(x_i,y_i)=(0,c)$, $P_i=(0,0)$ if $(x_i,y_i)=(0,-c)$, and $P_i=(u_i,v_i)$ with $u_i=(c+y_i)/(c-y_i)$, $v_i=2c(c+y_i)/((c-y_i)x_i)$ if $x_i\ne0$. Then $P_i\in E(k)$ and $P_1+P_2=P_3$ in the group $E(k)$.

When $d$ is not a square the Edwards law is complete, and the set of $k$-points of the Edwards curve with this law is a group isomorphic to $E(k)$.

## Depends on

- [Twisted Edwards curve](twisted-edwards-curve.md)
- [Twisted Edwards addition law](twisted-edwards-addition-law.md)
- [Montgomery curve](montgomery-curve.md)
- [The Weierstrass form of a Montgomery curve and its group law](edwards-addition-and-the-group-law-proof/montgomery-curve-weierstrass-form-and-group-law.md), for the group $E(k)$

## Proof depends on

- [Points of an Edwards curve on the associated Montgomery curve](edwards-addition-and-the-group-law-proof/edwards-points-on-the-montgomery-curve.md)
- [The neutral element and negatives under the point map](edwards-addition-and-the-group-law-proof/edwards-neutral-element-and-negatives.md)
- [Translation by the point of order two under the point map](edwards-addition-and-the-group-law-proof/edwards-translation-by-the-point-of-order-two.md)
- [Edwards sums with distinct $u$-coordinates and the chord formula](edwards-addition-and-the-group-law-proof/edwards-sum-and-the-chord-formula.md)
- [Edwards doubling and the tangent formula](edwards-addition-and-the-group-law-proof/edwards-doubling-and-the-tangent-formula.md)
- [The point map is a bijection for non-square $d$](edwards-addition-and-the-group-law-proof/edwards-point-map-is-a-bijection-for-nonsquare-d.md)
- [The twisted Edwards addition law preserves the curve](edwards-addition-law-preserves-the-curve.md)
- [The twisted Edwards addition law is complete when $a$ is a square and $d$ is not](twisted-edwards-addition-law-is-complete.md)

## Expansion

The points $P_i$ lie in $E(k)$ by [the first step](edwards-addition-and-the-group-law-proof/edwards-points-on-the-montgomery-curve.md), applied to $(x_3,y_3)$ through [closure of the addition law](edwards-addition-law-preserves-the-curve.md). The identity $P_1+P_2=P_3$ follows Bernstein and Lange's case split: an input equal to $(0,c)$ or an output equal to $(0,c)$ ([neutral element and negatives](edwards-addition-and-the-group-law-proof/edwards-neutral-element-and-negatives.md)); an input or an output equal to $(0,-c)$ ([translation by the point of order two](edwards-addition-and-the-group-law-proof/edwards-translation-by-the-point-of-order-two.md)); then, with $x_1,x_2,x_3\ne0$, the case $P_2=-P_1$, which forces $(x_3,y_3)=(0,c)$, the case $u_1=u_2$ with $v_2\ne-v_1$ ([tangent formula](edwards-addition-and-the-group-law-proof/edwards-doubling-and-the-tangent-formula.md)) and the case $u_1\ne u_2$ ([chord formula](edwards-addition-and-the-group-law-proof/edwards-sum-and-the-chord-formula.md)). For non-square $d$ the denominators never vanish ([completeness](twisted-edwards-addition-law-is-complete.md), after the scaling $(x,y)\mapsto(x/c,y/c)$ recorded there), so the Edwards law is defined on all pairs of $k$-points, and the [bijection](edwards-addition-and-the-group-law-proof/edwards-point-map-is-a-bijection-for-nonsquare-d.md) $P$ transports the group structure of $E(k)$ onto it.

## Sources

- D. J. Bernstein and T. Lange, "Faster addition and doubling on elliptic curves", *Advances in Cryptology (ASIACRYPT 2007)*, LNCS 4833, Springer, 2007, pp. 29–50, doi:10.1007/978-3-540-76900-2_3; numbering from the authors' version of 2007-09-06, <https://cr.yp.to/newelliptic/newelliptic-20070906.pdf>, Theorem 3.2 and the paragraph between Theorems 3.2 and 3.3 (p. 6), and the proof of Theorem 3.2 (pp. 7–8).
