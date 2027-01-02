# Averaged decoupling quantity for the moment curve

Use $n$, $K$, $M_n$, $I_i$, $g$, $\delta$, and the [multiscale quantity $D_t$](moment-curve-weighted-multiscale-quantity.md). Let $1\le p<\infty$ and $q\le s\le r$, and let $B^r\subset\mathbb R^n$ be a ball of radius $\delta^{-r}$.

In every $D_2(q,B^s,g)$ use $E=100n$ and the same equal subdivision of each $I_i$ into intervals of length $\delta^q$, requiring $1/(K\delta^q)$ to be a positive integer. Given a finite, nonempty, finitely overlapping cover $\mathcal B_s(B^r)$ of $B^r$ by balls $B^s$ of radius $\delta^{-s}$, such as the one below, define

$$
A_p(q,B^r,s,g)
=
\left(
\frac1{|\mathcal B_s(B^r)|}
\sum_{B^s\in\mathcal B_s(B^r)}
D_2(q,B^s,g)^p
\right)^{1/p}.
$$

Here $\mathcal B_s(B^r)$ is an indexed family, chosen independently of $g$, and $|\mathcal B_s(B^r)|$ counts its indices: a ball that occurs twice counts twice, in the denominator, in the sum and in the overlap. The notation $A_p(q,B^r,s)$ suppresses the fixed function $g$. Use the same weight throughout each identity between such quantities; a uniformly comparable weight gives comparable norms, not necessarily equal ones.

**Local covers.** Let $0<\delta\le1$ and $s\le r$. A *local cover* of $B^r$ is a finite, nonempty, indexed family of open balls of radius $\delta^{-s}$ that cover $B^r$, are all contained in $2B^r$, the ball with the same centre and twice the radius, and have an overlap on $\mathbb R^n$ that is bounded by a constant independent of $\delta$ and of $B^r$. Indices are counted, also when balls coincide. For $s=r$ take $B^r$ alone. In the same way speak of a local cover of a ball of radius $R$ by balls of radius $a\le R$, with a bound that depends neither on the two radii nor on the ball. The covers below are local covers. Estimates that pass from the small balls to $B^r$ need this condition, because a bounded overlap alone still allows balls far away from $B^r$.

**A cover at one scale.** Put $\rho=\delta^{-s}$ and $R=\delta^{-r}$, so that $\rho\le R$, and write $B(y,t)$ for the open ball of radius $t$ about $y\in\mathbb R^n$.

- If $\rho=R$, in particular if $s=r$, take $\mathcal B_s(B^r)=\{B^r\}$. Then $A_p(q,B^r,r)=D_2(q,B^r)$.
- If $\rho<R$, choose a maximal set $Y\subset B^r$ whose distinct points have distance at least $\rho/2$, and take $\mathcal B_s(B^r)=\{B(y,\rho):y\in Y\}$.

In the second case $Y$ is nonempty, and it is finite because $B^r$ is bounded. By maximality every point of $B^r$ has distance less than $\rho/2$ from a point of $Y$, so the balls cover $B^r$; they lie in the ball of radius $2R$ with the centre of $B^r$. Every $x\in\mathbb R^n$ lies in at most $5^n$ of them: if $x\in B(y_1,\rho)\cap\dots\cap B(y_k,\rho)$ with distinct $y_i\in Y$, then the balls $B(y_i,\rho/4)$ are disjoint and lie in $B(x,5\rho/4)$, and comparing volumes gives $k(\rho/4)^n\le(5\rho/4)^n$. So the overlap is bounded by a constant that depends only on $n$.

**Covers at successive scales.** Let $R_0>R_1>\dots>R_L$ be a finite list of radii with $R_i\le R_{i-1}/2$ for $1\le i\le L$, where $L$ is bounded independently of $\delta$. For each step from $R=R_{i-1}$ to $a=R_i$ fix once and for all a maximal set $Y_i$ in the ball of radius $R$ about $0$ whose distinct points have distance at least $a/2$. The children of a ball $B(x,R)$ are the balls $B(x+y,a)$ with $y\in Y_i$; they cover $B(x,R)$ by the argument above, and since $a\le R/2$ they lie in the doubled ball $B(x,2R)$.

- Start from one ball $B(x_0,R_0)$ and index each descendant by its full path $(y_1,\dots,y_i)\in Y_1\times\dots\times Y_i$, even when two paths end at the same ball. The descendants at level $i$ cover $B(x_0,R_0)$ by balls of radius $R_i$, and they lie in $B(x_0,2R_0)$ because $R_0+R_1+\dots+R_i<2R_0$. A point in the ball of radius $\lambda a$ about the centre of a child, $1\le\lambda\le2$, lies in the ball of radius $(1+\lambda/2)R$ about the centre of the parent, where again $1\le1+\lambda/2\le2$, and by comparing volumes at most $(4\lambda+1)^n\le9^n$ children of one parent come so close to it. So at most $9^{ni}$ paths of length $i$ end at a ball that contains a given point, a bound independent of $\delta$.
- For a nested average give each path the product of the reciprocals of the numbers of children of its successive parents. All balls at one level have the same number of children here, so this product is $1/(|Y_1|\cdots|Y_i|)$, and the nested average is the average over all paths. The average over distinct end balls can be different.

Use one such tree, fixed before $g$, for all averages in an iteration over several scales.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Weighted multiscale decoupling quantity for moment-curve interval families](moment-curve-weighted-multiscale-quantity.md)
- [Non-strictly separated sets](../../../Topology/general-topology/is-separated.md), for the centres of the cover

## Proof depends on

- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), for the overlap of the cover

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, §1, p. 634 (weight) and p. 635 (interval sums after Theorem 1.2); §3, p. 637 (fixed exponent); §8, pp. 656–657 (definitions of $D_t$ and $A_p$ before Theorem 8.3), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7). The paper asks for a finitely overlapping cover; the condition that the small balls lie in the doubled ball, the cover by a maximal separated set, the tree of covers and their overlap bounds are chosen here.
