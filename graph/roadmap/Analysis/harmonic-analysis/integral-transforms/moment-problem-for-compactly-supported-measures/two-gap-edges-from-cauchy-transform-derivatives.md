# Both endpoints of a real gap from derivatives of a Cauchy transform

Let $\mu$ be a finite positive Borel measure on $\mathbb R$, whose support $\operatorname{supp}\mu$ consists of the points all of whose open neighborhoods have positive mass, and let $c$ lie outside its support, with support points on both sides of $c$. Write $(a,b)$ for the component of $\mathbb R\setminus\operatorname{supp}\mu$ containing $c$; $a$ and $b$ are finite points of the support. Neither compact support nor an atom at either endpoint is required. For $z\in\mathbb C\setminus\operatorname{supp}\mu$ put $F(z)=\int(t-z)^{-1}\,d\mu(t)$, a holomorphic function there, and set

$$
 m_k=\frac{F^{(k+1)}(c)}{(k+1)!},\qquad H_n=(m_{i+j})_{0\le i,j\le n},\qquad J_n=(m_{i+j+1})_{0\le i,j\le n}.
$$

Let $l_n$ and $r_n$ be the minimum and maximum, respectively, of $v^{\mathsf T}J_nv/(v^{\mathsf T}H_nv)$ over real coefficient vectors with positive denominator. These quantities are defined even when $H_n$ is singular, and require only the derivatives of orders $1$ through $2n+2$. They satisfy

$$
 l_n\downarrow (a-c)^{-1},\qquad r_n\uparrow(b-c)^{-1}.
$$

In particular $l_n<0<r_n$ eventually. Thereafter $c+1/l_n$ increases (non-strictly) to $a$ **from below**, and $c+1/r_n$ decreases (non-strictly) to $b$ **from above**. For these $n$, the finite-data interval $(c+1/l_n,\,c+1/r_n)$ encloses the true gap; it need not itself be free of mass. If the support has $s$ points, both endpoints are exact for all $n\ge s-1$. If the support is infinite, neither reciprocal endpoint is attained by the corresponding extremal quotient at any finite $n$.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): $\mu$ is a finite positive measure.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): $\mu$ is defined on the Borel sets of $\mathbb R$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integral defining $F$.
- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): the sign convention $(t-z)^{-1}$; here $\mu$ need not have total mass $1$, and $z$ ranges over $\mathbb C\setminus\operatorname{supp}\mu$ rather than the upper half-plane.

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): determines a compactly supported measure from all moments; the two convergent bounds here can be formed from finite derivative data.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Expansion

A good expansion links:

- Holomorphy of $F$ off the support, with the Taylor coefficients $m_k=\int(t-c)^{-k-2}\,d\mu(t)$ at $c$ (no page yet).
- The transformed measure $\nu$, image of $(t-c)^{-2}\,d\mu$ under $t\mapsto(t-c)^{-1}$: $m_k$ are its moments, it is concentrated on $[(a-c)^{-1},(b-c)^{-1}]$ and charges every neighbourhood of both ends (no page yet).
- $l_n$ and $r_n$ as extrema of the polynomial Rayleigh quotient $\int sP^2\,d\nu/\int P^2\,d\nu$ over degree at most $n$, attained also for singular $H_n$ (no page yet).
- The lemma that these polynomial Rayleigh quotients approach the top of the support of a compactly supported measure (no page yet).
- Exactness for finitely supported $\mu$ and non-attainment for infinitely supported $\mu$ (no page yet).
- Definition of the support of a Borel measure on $\mathbb R$ and of a weighted image measure (no pages yet).
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.61)–(3.62), printed p. 112, for measure support and the Borel transform. The main result is derived here.
