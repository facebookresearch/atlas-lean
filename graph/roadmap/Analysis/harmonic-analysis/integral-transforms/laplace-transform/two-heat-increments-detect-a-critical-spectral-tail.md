# Two heat increments detect a critical spectral tail

Let $A\ge0$ be a possibly unbounded self-adjoint operator on a complex Hilbert space and let $f$ be any vector. Its finite positive spectral measure is $\mu(B)=\|E_A(B)f\|^2$. For $t>0$ write $d_t=(I-e^{-tA})f$ and define two real, nonnegative measurements

$$D_1(t)=\|d_t\|^2,\qquad D_2(t)=\langle d_t,d_{2t}\rangle.$$

Both $D_1(t)/t$ and $D_2(t)/t$ have finite limits as $t\downarrow0$ **if and only if** $x\mu((x,\infty))$ has a finite limit $L$ as $x\to\infty$. The measurements then have the respective limits

$$2L\log2,\qquad L(3\log3-2\log2).$$

This includes $L=0$ and requires neither a density nor any domain assumption on $f$. The first finite limit alone does **not** imply a tail limit, even for a nonnegative diagonal operator.

More precisely, set $\nu_x(B)=x\mu(xB)$ for Borel $B\subset(0,\infty)$. A limiting measure here is a subsequential vague limit of $\nu_x$ as $x\to\infty$, meaning convergence on continuous tests of compact support in $(0,\infty)$. For each $a\ge0$, the single-increment condition $D_1(t)/t\to a$ is equivalent to these two requirements:

1. $\sup_{x>0}x\mu((x,\infty))<\infty$;
2. every limiting measure $\nu$ satisfies $\nu(2B)=\nu(B)/2$ for all Borel $B\subset(0,\infty)$ and $2\int_{[1,2)} y\,d\nu(y)=a$.

Every positive dyadically scaling measure with that finite octave integral can occur as a limiting measure of a finite spectral measure having the stated slope. The mixed measurement forces the stronger conclusion $d\nu=L y^{-2}dy$ for every limiting measure.

## Depends on

- [The one-sided Laplace transform](laplace.md): use real Laplace variables $s>0$; none of the arguments requires analytic continuation in time. The interval $[1,2)$ includes its left endpoint only, so a point mass on a dyadic boundary is counted exactly once.

## Proof depends on

- [Scalar spectral measure of a vector](../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): use the spectral projection measure of $A$ on $[0,\infty)$ (the scalar measure linked here is its bounded-operator version). The bounded Borel multipliers $1-e^{-t\lambda}$ are self-adjoint and commute, so the scalar norm and product identities give $D_q(t)=\int k_q(t\lambda)d\mu(\lambda)$ for $q=1,2$, where $k_q(u)=(1-e^{-u})(1-e^{-qu})$. In particular $D_q\ge0$ and mass at zero is invisible. Conversely every finite positive measure on $[0,\infty)$ is represented by multiplication by $\lambda$ on its natural domain in $L^2(\mu)$ and the constant vector one.
- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md): a finite limit of $D_1(t)/t$ implies the first requirement: $k_1(\lambda/x)\ge(1-e^{-1})^2$ on $\lambda>x$, so $x\mu((x,\infty))\le xD_1(1/x)/(1-e^{-1})^2$; on bounded $x$ use finiteness of $\mu$. Under that requirement write $C=\sup_x x\mu((x,\infty))$. Every rescaling has tail $\nu_x((y,\infty))\le C/y$. To obtain subsequential compactness directly, for any $x_i\to\infty$ extract a diagonal subsequence on which these decreasing tails converge at every positive rational. Their right-continuous monotone extension (take the limit from rationals above) is bounded by $C/y$, tends to zero at infinity and defines a positive Stieltjes measure $\nu$ by tail differences on intervals $(a,b]$. Squeezing between rational values gives convergence of the tails at all its continuity points. Step approximation with such endpoints gives vague convergence. Conversely for any vague convergence of these measures the same tail convergence holds at continuity points: truncate at a large continuity point using the uniform bound $C/y$, and sandwich interval indicators by continuous tests. In particular every limit retains the bound $C/y$. No compactness near zero is being asserted for the unweighted measures.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): no part of either heat measurement is lost in passing to a vague limit. For any measure $\eta$ with the common tail bound, $\int_{(0,\epsilon]} y^2d\eta\le\int_0^\epsilon 2y\eta((y,\infty))dy\le2C\epsilon$ by integrating the squared truncation $\min(y,\epsilon)^2$. Also $\eta((R,\infty))\le C/R$. Since $0\le k_q(sy)\le\min(1,qs^2y^2)$, cutoff at both ends yields convergence on these kernels for every $s>0$. If $D_q(t)/t\to a_q$, it follows that

$$J_q(s):=\int k_q(sy)\,d\nu(y)=\lim_i x_iD_q(s/x_i)=s a_q.$$

Conversely, if every limit has $J_q(1)=a_q$, subsequential compactness and this convergence force the full slope to exist and equal $a_q$. We may twice differentiate $J_q$ under the integral on compact intervals of $s>0$: at small $y$ each of the first two derivatives is $O(y^2)$ there, and at large $y$ the derivatives are polynomial factors times decaying exponentials. These bounds are integrable by the tail estimates. Set $H(s)=\int y^2 e^{-sy}\,d\nu(y)$. For $J_1$ linear the equation $J_1''=0$ becomes $4H(2s)=2H(s)$. If $J_2$ is linear too, $9H(3s)=H(s)+4H(2s)=3H(s)$.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](uniqueness-of-laplace-transforms-for-finite-nonn.md): let $\gamma(dy)=y^2\nu(dy)$. Though $\gamma$ need not be finite, $e^{-sy}\gamma$ is finite for every $s>0$. Thus measures on $(0,\infty)$ of this type with the same Laplace transform are equal: damp by $e^{-y}$, compare transforms at the nonnegative integers, then remove the strictly positive weight. The first identity for $H$ says the pushforward of $\gamma$ by $y\mapsto 2y$ has transform $H(2s)=H(s)/2$. Hence $\gamma(2B)=2\gamma(B)$, or $\nu(2B)=\nu(B)/2$. If the second identity holds as well, the continuous function $sH(s)$ is invariant under multiplication by both 2 and 3 and their inverses. The additive group generated by $\log2,\log3$ is dense: their ratio is irrational by unique prime factorization, and the pigeonhole principle applied modulo $\log2$ yields arbitrarily small nonzero differences in this group, whose integer multiples approximate any real number. Hence $sH(s)=L$ is constant with $L\ge0$. The transform $L/s$ is that of $L\,dy$, so uniqueness gives $\nu(dy)=L y^{-2}dy$. The value of $L$ is fixed by the first slope as shown below, independently of subsequence.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): for a dyadic limit $\nu$, the measure $y\,d\nu$ is invariant under doubling. Partition $(0,\infty)$ into $2^j[1,2)$ for all integers $j$. At each $s>0$ one obtains

$$J_1'(s)=2\int_{[1,2)}\sum_{j\in\mathbb Z}\big(e^{-s2^j y}-e^{-s2^{j+1}y}\big)y\,d\nu(y)=2\int_{[1,2)}y\,d\nu(y).$$

The summands are nonnegative and telescope from one to zero. Also $J_1(s)\to0$ at zero by dominated convergence using the integrable $k_1(y)$ for $s\le1$. This proves the claimed single-slope characterization in both directions. For the continuous limit $Ly^{-2}dy$, substitution and integration by parts give

$$J_q(1)=L\int_0^\infty \frac{k_q(y)}{y^2}\,dy=L\big[(1+q)\log(1+q)-q\log q\big].$$

Indeed the boundary terms vanish and $k_q'(y)=(e^{-y}-e^{-(1+q)y})+q(e^{-qy}-e^{-(1+q)y})$. Integrating each difference divided by $y$ gives the logarithm of the ratio of its rates, by writing it as the integral of $e^{-uy}$ over the interval of rates and using Tonelli. In particular the first slope identifies $L=a_1/(2\log2)$. All subsequential limits then have tail $L/y$, continuous at one, forcing $x\mu((x,\infty))\to L$. Conversely that tail limit gives the uniform bound and $\nu_x((y,\infty))\to L/y$ at every $y>0$. Thus every limit is the indicated continuous measure, and both heat slopes follow from the kernel cutoff and integral computation. The reasoning includes the zero measure as the only possible limit when $L=0$.

To realize a specified dyadic $\nu$ with a finite octave integral, take $\mu=\nu|_{[1,\infty)}$, a finite measure since the masses on successive octaves are geometric. Its tail is bounded by a constant times $1/y$ globally, as is the tail of $\nu$. The rescaled measures for $x=2^j$ agree with $\nu$ on each compact subinterval of $(0,\infty)$ for all sufficiently large $j$. For the full, untruncated $\nu$ the preceding octave calculation gives exactly $J_1(t)=at$; restricting to $[1,\infty)$ changes this by at most $t^2\int_{(0,1)}y^2d\nu=O(t^2)$. Hence the finite measure has the required slope, not just along dyadic times. In particular take the diagonal operator with eigenvalues $2^j$ and squared vector coefficients $2^{-j}$, $j=0,1,\ldots$. The full dyadic extension has one unit atom in $[1,2)$, so $D_1(t)/t\to2$. Yet $x\mu((x,\infty))$ equals one at $x=2^j$ and tends to two along $x=2^j-1$ as $j\to\infty$. Thus the second slope does not exist for this example.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), §3.1, Theorem 3.2, (3.30)–(3.33), printed pp. 104–105, for the scalar spectral calculus and products of bounded Borel multipliers. The two-increment tail criterion, the dyadic limiting-measure classification, the realization and the atomic obstruction are deductions here.
