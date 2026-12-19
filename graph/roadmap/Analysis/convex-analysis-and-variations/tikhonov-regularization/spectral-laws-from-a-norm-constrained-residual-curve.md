# Spectral laws from a norm-constrained residual curve

For a bounded operator $A:\mathcal H\to\mathcal K$ between complex Hilbert spaces and a unit datum $y\in\mathcal K$, observe the minimum **squared** residual at a **squared** norm budget:

$$F(p)=\min_{\|x\|^2\le p}\|Ax-y\|^2,\qquad p\ge0.$$

The curve determines exactly the scalar spectral probability $\mu$ of $T=AA^*$ at $y$. Every compactly supported probability on $[0,\infty)$ occurs. This concerns only squared singular values seen by the datum, not multiplicities on unseen summands or the singular vectors of $A$. Except for the constant curve $F\equiv1$, **any open interval of budgets on which the curve is nonconstant** suffices for uniqueness among all such laws.

The smallest limiting squared residual is $\mu(\{0\})$. The budget at which this limit is reached is

$$p_* = \int_{(0,\infty)} t^{-1}\,d\mu(t).$$

If $p_*<\infty$ the curve is constant at its limiting residual from $p_*$ onward. If $p_*=\infty$ it strictly decreases at every finite budget and no vector attains the unrestricted infimum. For $\mu=\delta_0$ the plateau starts at zero. A segment of a plateau alone does not in general identify the law.

There is a sharp finite-data version. Suppose $\mu$ has at most $k$ support points, $k\ge2$, possibly including zero. At any labeled budget $0<p_0<p_*$, the **jet through order $2k-2$** (the values of $F,F',\ldots,F^{(2k-2)}$ at $p_0$) determines the entire law. In general order $2k-3$ fails even for laws on exactly $k$ strictly positive sites. The assertion is for exact derivatives at an active budget, not an estimate of them from noisy samples.

## Depends on

- [Tikhonov functional](tikhonov-functional.md): the Tikhonov penalty parameter multiplies $\|x\|^2$ in $\|Ax-y\|^2+\lambda\|x\|^2$. The residual curve does not label this parameter for the observer. The law used below is characterized by $\int f\,d\mu=\langle y,f(T)y\rangle$ for continuous real $f$ on $[0,\|A\|^2]$.

## Proof depends on

- [Existence and uniqueness of the Tikhonov minimizer](exists-unique-tikhonov-minimizer.md): for $\lambda>0$ the penalized minimizer is $x_\lambda=A^*(T+\lambda I)^{-1}y$: it solves $(A^*A+\lambda I)x=A^*y$. Its budget $P(\lambda)$ and unpenalized residual $R(\lambda)$ follow by functional calculus, since $y-Ax_\lambda=\lambda(T+\lambda I)^{-1}y$:

$$ P(\lambda)=\int\frac{t}{(t+\lambda)^2}\,d\mu(t),\qquad R(\lambda)=\lambda^2\int\frac{1}{(t+\lambda)^2}\,d\mu(t).$$

If $\mu$ has positive mass away from zero, $P'(\lambda)=-2\int t(t+\lambda)^{-3}\,d\mu<0$. Both functions are real analytic at every positive parameter (use the uniformly converging local resolvent power series). The budget decreases from $p_*$ to zero by monotone convergence and the large-parameter bound. For $p=P(\lambda)$, minimizing the penalized functional proves constrained optimality at $x_\lambda$, and hence $F(p)=R(\lambda)$. At $p=0$ the only admissible vector is zero, so $F(0)=1$. Differentiation gives $R'=-\lambda P'$, so on $(0,p_*)$ the analytic inverse parameter is $\lambda=-F'(p)$ and $F''(p)=-1/P'(\lambda)>0$.

As $\lambda\downarrow0$, dominated convergence gives $R(\lambda)\to\mu(\{0\})$. This is a lower bound for every residual because $\ker T=\ker A^*$ is orthogonal to the range of $A$, and the projection of $y$ there has squared norm $\mu(\{0\})$. If $p_*<\infty$, the vectors $x_\lambda$ converge in norm: the squared distance between two of them is the integral of $t|(t+\lambda)^{-1}-(t+\lambda')^{-1}|^2$, which tends to zero by domination by $1/t$ on $t>0$ (zero integrand at $t=0$). Their limit attains the lower bound with squared norm $p_*$. For $p<p_*$ the displayed formula has a strictly positive contribution beyond the zero atom, so no smaller budget attains that value. This proves the plateau and nonattainment claims, including the constant case directly if $A^*y=0$. Conversely given a compact law on $[0,\infty)$ take both spaces $L^2(\mu)$, $y=1$ and multiplication by $\sqrt t$ for $A$.
- [Quadratic identity for the Tikhonov functional at a normal-equation solution](tikhonov-functional-add-of-normal-equati.md): the normal-equation identity bounds every competitor's penalized value below by the one computed here. In particular the minimum penalized value is $R+\lambda P$ and satisfies

$$ S(\lambda):=\frac{F(p)+\lambda p}{\lambda}=\int\frac{d\mu(t)}{t+\lambda},\qquad p=P(\lambda).$$

Thus the values and slopes along a strictly decreasing subarc supply the Stieltjes transform on an open parameter interval. Two realizations agreeing there have identical transforms for all $\lambda>0$ by real analyticity. Expanding at infinity beyond both compact supports gives equal moments of every order, hence equal measures by [Compactly supported measures are determined by their moments](../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md) on a common compact interval. Any nonconstant open arc contains a strictly decreasing subarc by the forward description. Conversely equal laws give identical curves by those same formulas.

**Extracting moments at a labeled budget.** Fix $p_0$ in the active interval and $a=-F'(p_0)>0$. Define $M_n=\int(t+a)^{-n}d\mu(t)$, with $M_0=1$. The value and slope give $M_2=F(p_0)/a^2$ and $M_1=p_0+aM_2$. For $j\ge1$ one has

$$P^{(j)}(a)=(-1)^j(j+1)!\,(M_{j+1}-a M_{j+2}).$$

This follows by differentiating the budget integral, substituting $t=(t+a)-a$. The inverse of $p\mapsto-F'(p)$ is $P$ near $a$. For each $j\ge1$, the jet of $F$ through order $j+1$ gives $P^{(j)}(a)$: differentiate the inverse identity repeatedly, dividing by the nonzero first derivative. Equivalently invert the Taylor series with nonzero linear term through that degree. Therefore the order-$r$ jet gives $M_0$ through $M_{r+1}$ for every $r\ge1$. Conversely at the same $a>0$, equality of these moments for two nonconstant models gives the same $p_0$, $F(p_0)$, slope and derivatives through order $r$: the formula gives equal budget derivatives through $r-1$, and the locally invertible budget series gives equal parameter derivatives through that order.

**Finite support and sharpness.** For $r=2k-2$ we know the moments through $2k-1$ of $v=(t+a)^{-1}$. Two laws each on at most $k$ sites and with these moments agree: their difference is on at most $2k$ sites, and polynomials of degree at most $2k-1$ interpolate the indicator of each site in their union. For explicit inversion, form the $k$-by-$k$ matrix $(M_{i+j})_{0\le i,j<k}$. Its rank $l$ is the number of distinct sites, by its factorization as a Vandermonde matrix times the positive diagonal of weights times its transpose. The leading $l$-by-$l$ block is therefore invertible. Solve for the monic polynomial $q(v)=\sum_{j=0}^l q_j v^j$ with $q_l=1$ using $\sum_{j=0}^l q_j M_{i+j}=0$ for $0\le i<l$; the product of the $l$ site factors solves these equations, so its roots give the sites. Recover weights by the first $l$ moment equations and send $v$ to $1/v-a$.

For the lower bound take $a=1$ and any $2k$ distinct ordered numbers $v_i$ in $(0,1)$. Write $q(v)=\prod_i(v-v_i)$. The weights $1/q'(v_i)$ alternate in sign. They annihilate every polynomial of degree at most $2k-2$, since they give its coefficient of degree $2k-1$ in the Lagrange interpolation formula. Their positive and negative parts therefore have the same total mass; normalize them separately to obtain two distinct positive $k$-site laws with identical moments through $2k-2$. Transform their sites to $t_i=1/v_i-1>0$. At penalty one the common budget is $M_1-M_2>0$ and strictly less than $p_*$ in each model. The converse jet calculation yields identical constrained jets through $2k-3$ there, despite different spectra.
- [Hausdorff positivity criterion](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): here is an exact range test for a proposed full curve, not just for data promised to be realizable. The constant one is realized by $\delta_0$. Otherwise select an interior budget $p_0>0$ where the proposed curve is real analytic on a neighborhood, has negative slope and positive second derivative. If there is no such budget, reject. A genuine nonconstant curve always has one. Use the preceding jet formulas there to compute all $M_n$, and put $c_n=a^n M_n$. Test $c_0=1$ and $\sum_{j=0}^m(-1)^j\binom mj c_{i+j}\ge0$ for all $m,i\ge0$. These are exactly the one-variable Hausdorff conditions for a probability on $[0,1]$. Its restriction to $[0,1]$ is a probability by $c_0=1$, unique by the same moment-determinacy result, and is to be the law of $z=a/(t+a)$. Require that its support stay a positive distance from zero, not merely that it have no atom there: boundedness of $A$ means bounded $t$. Push it forward by $z\mapsto a(1/z-1)$ to obtain a compact candidate law $\mu$, and recompute the complete curve using the forward formulas, including $F(0)$ and any plateau. Require agreement at all supplied budgets. Necessity has been shown, and sufficiency follows by the multiplication realization. The final comparison prevents arbitrary changes outside the arc from passing a local test. For data on a nonflat open interval only, use the same local construction and compare on that interval.

## Related topics

- [Morozov's discrepancy principle for Tikhonov regularization](../../operator-theory/compact-and-fredholm/ill-posed-equations-and-spectral-regularization/morozov-discrepancy-principle-tikhonov.md): this forward result selects a penalty for a known operator and a specified residual tolerance. Here the operator is not given: the constrained optimum curve is the observation. A finite jet at a labeled active budget suffices when a bound on the number of distinct spectral sites is known, not merely a bound on their locations.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.33), printed pp. 104–105, for the spectral integral, its vector-state norm and expectation, adjoint and product rules. The inverse from the constrained residual curve, its range and plateau tests, and the sharp finite-jet count are deductions here.
