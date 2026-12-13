# Largest possible endpoint atom from finitely many interval moments

Let $\mu$ be a finite positive Borel measure with infinite support contained in $[a,b]$, $a<b$, and let $m_j=\int t^j\,d\mu(t)$. For $n\ge1$, consider all positive measures $\nu$ on $[a,b]$ with these same moments for $0\le j\le 2n$. With $H=(m_{i+j})_{0\le i,j\le n}$ and $v(t)=(1,t,\ldots,t^n)^{\mathsf T}$, the greatest possible mass at the left endpoint is

$$
 M_n=\max_\nu\nu(\{a\})=\frac{1}{v(a)^{\mathsf T}H^{-1}v(a)}.
$$

There is exactly one maximizing measure. Define $p(t)=M_n v(t)^{\mathsf T}H^{-1}v(a)$. Its $n$ zeros are distinct and interior. With $t_0=a$ and $t_1,\ldots,t_n$ these zeros, write $l_i$ for the cardinal polynomial of degree at most $n$ satisfying $l_i(t_j)=\delta_{ij}$. The maximizer puts mass $\int l_i^2\,d\mu>0$ at $t_i$, and no mass elsewhere. In particular all its nodes and weights are determined by the given moments. As further moments of the same $\mu$ are included, $M_n$ decreases non-strictly to $\mu(\{a\})$.

## Depends on

- [Orthogonal polynomial for a weight](../../../numerical-analysis/numerical-quadrature/orthogonal-polynomial-for-a-weight.md): orthogonality here uses integration against a finite positive measure, not necessarily against a density. In particular the modified inner product used below has measure $(t-a)d\mu(t)$. Infinite support ensures every nonzero polynomial has positive squared norm for both measures.

## Proof depends on

- [Zeros of orthogonal polynomials](../../../numerical-analysis/numerical-quadrature/zeros-of-orthogonal-polynomials.md): for coefficient vector $c$, the squared norm of $v(t)^{\mathsf T}c$ is $c^{\mathsf T}Hc$, hence $H$ is positive definite. Minimize this quadratic form with $v(a)^{\mathsf T}c=1$. The displayed polynomial $p$, using initially the matrix expression for $M_n$, satisfies $p(a)=1$ and $\int p h\,d\mu=M_n h(a)$ for every real polynomial $h$ of degree at most $n$. Thus $\int p^2\,d\mu=M_n$, and every other normalized trial polynomial has additional squared norm equal to that of its difference from $p$. For any competing measure, $\nu(\{a\})\le\int p^2\,d\nu=M_n$ by moment matching. Taking $h(t)=(t-a)r(t)$ for $\deg r<n$ shows that $p$ is orthogonal to every such $r$ in the modified inner product. It must have degree $n$, since otherwise $r=p$ contradicts positivity. To see the zero argument for possibly singular measures, multiply $p$ by the product of $(t-s)$ over its distinct sign changes in $(a,b)$. The resulting polynomial has one sign on the whole interval and only finitely many zeros, so its modified integral is nonzero. Fewer than $n$ sign changes would contradict orthogonality; thus all $n$ roots are simple and interior.
- [Gaussian quadrature is exact to degree 2n + 1](../../../numerical-analysis/numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md): use polynomial division with the endpoint included. Divide any $f$ of degree at most $2n$ by $(t-a)p(t)$: the quotient has degree at most $n-1$ and the remainder degree at most $n$ (allow the zero polynomial). The multiple integrates to zero by modified orthogonality and vanishes at all the nodes. The remainder equals $\sum_i f(t_i)l_i$, so the weights $w_i=\int l_i\,d\mu$ reproduce every specified moment. In particular applying this identity to $l_i^2$ gives $w_i=\int l_i^2\,d\mu>0$. Since $l_0=p$, $w_0=M_n$, proving attainment. Equality in the original bound forces $\int_{(a,b]}p^2\,d\nu=0$, hence support on the displayed nodes only. Integrating each $l_i$ then forces the weight $w_i$, proving uniqueness. Finally the moment classes are nested, and the test polynomial $((b-t)/(b-a))^n$ is one at $a$ and has absolute value at most one. Its squared integral tends to $\mu(\{a\})$ by dominated convergence. The minimum squared norm is no larger, while the original $\mu$ is admissible for every $n$. This proves the asserted limit.

## Related topics

- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): gives uniqueness from the entire moment sequence; the finite-data problem here instead identifies the largest admissible endpoint mass.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=276), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §10.3, setup and final parenthetical note of Problem 10.4, printed p. 264, for orthogonal polynomials with a measure in place of a weight density. The problem asks for a three-term recurrence; the endpoint mass bound, its unique maximizer and its monotone limit are deductions here and do not use that recurrence.
