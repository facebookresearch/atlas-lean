# Both endpoints of a real gap from derivatives of a Cauchy transform

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and let $c$ lie outside its support, with support points on both sides of $c$. Write $(a,b)$ for the component of $\mathbb R\setminus\operatorname{supp}\mu$ containing $c$. Neither compact support nor an atom at either endpoint is required. For $F(z)=\int(t-z)^{-1}\,d\mu(t)$ set

$$
 m_k=\frac{F^{(k+1)}(c)}{(k+1)!},\qquad H_n=(m_{i+j})_{0\le i,j\le n},\qquad J_n=(m_{i+j+1})_{0\le i,j\le n}.
$$

Let $l_n$ and $r_n$ be the minimum and maximum, respectively, of $v^{\mathsf T}J_nv/(v^{\mathsf T}H_nv)$ over real coefficient vectors with positive denominator. These quantities are defined even when $H_n$ is singular, and require only the derivatives of orders $1$ through $2n+2$. They satisfy

$$
 l_n\downarrow (a-c)^{-1},\qquad r_n\uparrow(b-c)^{-1}.
$$

In particular $l_n<0<r_n$ eventually. Thereafter $c+1/l_n$ increases to $a$ **from below**, and $c+1/r_n$ decreases to $b$ **from above**. The finite-data interval encloses the true gap; it need not itself be free of mass. If the support has $s$ points, both endpoints are exact for all $n\ge s-1$. If the support is infinite, neither reciprocal endpoint is attained by the corresponding extremal quotient at any finite $n$.

## Depends on

- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the sign convention is $(t-z)^{-1}$, as in the Stieltjes transform for probability measures; normalization by total mass is not needed. The support consists of points all of whose open neighborhoods have positive mass. In particular $a,b$ are finite points of the support.

## Proof depends on

- [Rayleigh quotient of a shifted operator](../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/rayleigh-quotient-algebra-map-sub.md): put $y=(t-c)^{-1}$ on the support and define the image measure $\nu$ by $\nu(E)=\int\mathbf 1_E(y)y^2\,d\mu(t)$. If $d=\operatorname{dist}(c,\operatorname{supp}\mu)>0$, then $|y|\le 1/d$. For $|h|<d$, the geometric series $1/(t-c-h)=\sum_{k\ge0} h^k y^{k+1}$ may be integrated termwise: on $|h|\le d/2$ its terms are bounded by $2^{-k}/d$, and the same reasoning works on each smaller closed disk of radius below $d$. Thus $m_k=\int y^k\,d\nu$. The smallest and largest points of $\operatorname{supp}\nu$ are $l=(a-c)^{-1}$ and $r=(b-c)^{-1}$. Indeed the change of variable is decreasing on each side of $c$, all images lie in $[l,r]$, and neighborhoods of $l,r$ pull back to neighborhoods of $a,b$ on which the weight $y^2$ stays positive and bounded away from zero. For $P(y)=\sum_{i=0}^n v_i y^i$ the quotient is therefore $\int yP^2\,d\nu/\int P^2\,d\nu$, the Rayleigh quotient of multiplication by $y$. A polynomial of zero squared norm vanishes $\nu$-almost everywhere, so it contributes nothing to either bilinear form when paired with any polynomial. On the finite-dimensional space of polynomial classes modulo these null vectors the unit sphere is nonempty and compact, and the numerator is continuous there. This proves existence of the extrema without inverting $H_n$. Nesting the trial spaces proves monotonicity, and the support bounds keep the extrema between $l$ and $r$.
- [Moment bounds confine the support](measure-lt-abs-eq-zero-of-integral-pow-l.md): use powers to separate a neighborhood of an endpoint from frequencies farther away. Choose $B>\max(|l|,|r|)$ and $0<\delta<r-l$. For the trial polynomial $P_n(y)=(B+y)^n$, the probability measure proportional to $P_n^2\,d\nu$ puts on $[l,r-\delta]$ mass at most $\nu(\mathbb R)/\nu((r-\delta/2,r])$ times $[(B+r-\delta)/(B+r-\delta/2)]^{2n}$. The denominator mass is positive by the support property, and the ratio inside the brackets is strictly smaller than one. Its mean thus has limit inferior at least $r-\delta$ and never exceeds $r$. Letting $\delta$ decrease to zero proves $r_n\to r$. Applying this same argument to $-y$ (equivalently using $(B-y)^n$) proves $l_n\to l$. The endpoint estimates follow by taking reciprocals after both signs are correct. For a finite support, the degree-$s-1$ polynomial that vanishes at all transformed support points except the desired endpoint has a nonzero denominator and achieves that endpoint. For infinite support, a nonzero polynomial has only finitely many zeros, and the image has infinitely many support points since the transformation is injective and the weight is positive there. Equality at $r$ would force $(r-y)P(y)^2$ to vanish on this entire support by nonnegativity and continuity; this is impossible. The lower endpoint is identical with $y-l$ in place of $r-y$.

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): determines a compactly supported measure from all moments; the two convergent bounds here can be formed from finite derivative data.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.61)–(3.62) and Theorem 3.9, printed p. 112, for measure support, the Borel transform and its holomorphy off the support; (3.67)–(3.68), printed p. 113, for integration against an image measure. The weighted inverse-moment matrices, the two monotone gap-edge estimates and their finite-support behavior are deductions here.
