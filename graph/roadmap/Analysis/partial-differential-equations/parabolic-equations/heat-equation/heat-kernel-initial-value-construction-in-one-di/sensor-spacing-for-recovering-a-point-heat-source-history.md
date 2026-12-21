# Sensor spacing for recovering a point heat source history

On the infinite line, with known diffusivity $\kappa>0$ and no background heat, a source at the origin injects heat at times before a known final time $T>0$. Describe its history by a nonnegative Borel measure $Q$ on the **ages** $(0,T]$: heat of age $t$ was injected at time $T-t$. An initial impulse is allowed, but not an injection at the observation instant. Assume $\int t^{-1/2}\,dQ(t)<\infty$, exactly the requirement that the final center temperature be finite. The final profile is

$$
 U(x)=\int_{(0,T]}\frac{e^{-x^2/(4\kappa t)}}{\sqrt{4\pi\kappa t}}\,dQ(t).
$$

Given the exact measurements $U(0)$ and $U(x_n)$ for $0<x_1<x_2<\cdots\to\infty$, **every admissible history is uniquely determined if and only if**

$$\sum_{n=1}^{\infty}\frac{1}{x_n^2}=\infty.$$

When the series converges, two distinct nonzero nonnegative histories have the same readings, including the center, and differ at an unmeasured location. For example, $x_n=d\sqrt n$ suffices but $x_n=dn$ does not, for any $d>0$.

There is also a sharp finite-data prediction result, for a separate **signed** source class. Fix a length $d>0$, put $b=d^2/(4\kappa)$ and define

$$
 v(t)=e^{-b(1/t-1/T)},\qquad \nu=v_*\big((4\pi\kappa t)^{-1/2} Q\big),\qquad Y(a)=e^{ba/T}U(d\sqrt a),\quad a\ge0.
$$

Assume $d\nu=f(v)\,dv$ with real $\|f\|_{L^2(0,1)}\le M$, $M\ge0$. For a finite nonempty set $J$ of distinct exponents $\lambda\ge0$, measure $Y(\lambda)$, $\lambda\in J$. The least possible worst-case absolute error over **all** predictors of the physical temperature $U(d\sqrt a)$, for any $a\ge0$, is

$$
 e^{-ba/T}\frac{M}{\sqrt{2a+1}}\prod_{\lambda\in J}\frac{|a-\lambda|}{a+\lambda+1}.
$$

A linear predictor attains the bound; opposite signed histories with identical readings attain its worst-case obstruction. This norm budget is on the reweighted density in $v$, not on the density in injection time. No such norm budget is needed for the uniqueness criterion above.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): the unit impulse of age $t>0$ at the origin has final density $(4\pi\kappa t)^{-1/2}\exp[-x^2/(4\kappa t)]$. The age convention keeps the width proportional to the square root of elapsed time, not to the square root of the injection time.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): in the prediction assertion the underlying measure for $L^2$ is ordinary Lebesgue measure on $(0,1)$. When using a signed $Q$, impose the weighted integrability assumption on its total variation.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): superposing impulses gives the stated Gaussian mixture. More precisely the retarded heat kernel for an injection at time $T-t$ solves the heat equation with unit spacetime source there. Integrating its weak identity against $dQ(t)$ gives the weak identity for the combined source: for compactly supported smooth spacetime tests, the derivatives of the test are bounded, each spatial Gaussian has mass one, the time support is bounded, and $Q$ is finite since $t\le T$. This justifies the interchange also for the total variation of an admissible signed history. Evaluating the resulting mild solution at the final time gives the displayed integral.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the Gaussian integrand at that time is bounded by $(4\pi\kappa t)^{-1/2}$, giving well-defined continuous sensor readings by dominated convergence. The function $v(t)$ is an increasing bijection $(0,T]\to(0,1]$, with inverse $t=(T^{-1}-b^{-1}\log v)^{-1}$. Multiplication by $e^{ba/T}$ turns each reading exactly into a moment:

$$Y(a)=\int_{(0,1]}v^a\,d\nu(v).$$

In particular $Y(0)$ is the total mass of $\nu$. Conversely any finite positive measure on $(0,1]$ pulls back under this bijection; multiplying the pullback by $\sqrt{4\pi\kappa t}$ gives an admissible $Q$ and reverses the transformation. The same holds for finite signed measures. Regard $\nu$ on $[0,1]$ with zero mass at zero; no unobservable atom of age zero is introduced. The sensor exponents are $\lambda_n=(x_n/d)^2$, so the divergence test is unchanged by $d$.
- [Closed subspaces as ranges of orthogonal projections](../../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): we first compute a distance that applies even to the derivative powers needed below. For any finite set $J$ of distinct real $\lambda>-1/2$ let $V_J$ be the real $L^2(0,1)$ span of $v^\lambda$. These powers are independent: a vanishing finite combination vanishes everywhere on $(0,1)$ by continuity, and division by the smallest power and passage to zero gives its coefficient zero, successively. For $a>-1/2$, $a\notin J$, let $g=v^a-P_{V_J}v^a=v^a-\sum c_\lambda v^\lambda$. Its moments are the rational function

$$
 R(s)=\int_0^1 v^s g(v)\,dv=\frac1{s+a+1}-\sum_{\lambda\in J}\frac{c_\lambda}{s+\lambda+1},\qquad s>-1/2.
$$

Orthogonality gives zeros at all points of $J$. With the common denominator $(s+a+1)\prod_{\lambda\in J}(s+\lambda+1)$ the numerator has degree at most $|J|$; consequently it is a constant times $\prod_{\lambda\in J}(s-\lambda)$. Multiply the rational identity by $s+a+1$ and evaluate at $s=-a-1$ algebraically. The left value there is one, so the constant is $\prod_{\lambda\in J}(a-\lambda)/(a+\lambda+1)$. Since $\|g\|_2^2=\langle v^a,g\rangle=R(a)$, the distance is exactly

$$D_J(a)=\frac1{\sqrt{2a+1}}\prod_{\lambda\in J}\frac{|a-\lambda|}{a+\lambda+1}.$$

For $a\in J$ the distance and the product are both zero. For an increasing union of finite spans the distance to its closed span is the limit of the finite distances: approximate any vector of the closure arbitrarily well by one in some finite span.
- [Compactly supported measures are determined by their moments](../../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md): suppose $\sum 1/\lambda_n$ diverges. To handle **measures**, not just square-integrable densities, we need uniform approximation. Fix a positive integer $k$. Approximate $kv^{k-1}$ in $L^2$ by linear combinations of $v^{\lambda_n-1}$ using only the tail with $\lambda_n>1$. Indeed the distance formula with target exponent $k-1$ gives zero in the limit. If not already zero, its factors for $\lambda_n>k$ are $1-(2k-1)/(\lambda_n+k-1)$, whose product tends to zero since the subtracted terms have divergent sum and $1-u\le e^{-u}$. Multiplication by $k$ does not affect approximability. Integrating the approximants from zero to $v$ yields combinations of $v^{\lambda_n}$ converging **uniformly** to $v^k$: each primitive’s error is bounded by the $L^2$ norm of the derivative error by Cauchy–Schwarz on $[0,v]$. Thus equal finite-measure sensor moments imply equal moments of each positive integer order. The center supplies order zero. Moment uniqueness on $[0,1]$ gives equality of the measures, and the bijection gives equality of their physical histories.

If $\sum 1/\lambda_n$ converges, fix any $a>0$ different from every sensor exponent. For $J_N=\{0,\lambda_1,\ldots,\lambda_N\}$, the finite distances $D_{J_N}(a)$ tend to a strictly positive limit: the finitely many initial factors are nonzero, and the tail factors $1-(2a+1)/(a+\lambda_n+1)$ have summable losses (use $-\log(1-u)\le2u$ for $0\le u\le1/2$). Subtract the projection of $v^a$ onto the closed span of all observed powers, including the constant. Its real residual $h$ is nonzero, integrates to zero, and satisfies $\int_0^1 v^a h(v)\,dv=\|h\|_2^2>0$. Therefore $h_+\,dv$ and $h_-\,dv$, the positive and negative parts separately, are finite, nonzero positive measures with identical observed moments but different target moments. Neither charges zero. Pulling them back as above produces the required positive heating histories. This proves both directions for strictly increasing **real** exponents tending to infinity.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): finally let $J$ be the finite measured set in the signed prediction problem. Predict $Y(a)$ by $\langle f,P_{V_J}v^a\rangle=\sum_{\lambda\in J} c_\lambda Y(\lambda)$, which uses only the readings. The residual error is bounded by $M D_J(a)$. If $M D_J(a)>0$, take $f=\pm M g/D_J(a)$ with the finite-span residual $g$ above. These densities lie on the budget sphere, induce actual finite signed histories, and have zero readings at all measured exponents, while the target readings are $\pm M D_J(a)$. Every predictor at this same data record errs by at least $M D_J(a)$ on one of the pair; the stated linear predictor attains that error. If $M=0$ the only density is zero, and if $a\in J$ one reads the target directly. Multiplication by $e^{-ba/T}$ converts the normalized error and the predictor to the physical temperature in all cases.

## Related topics

- [Müntz–Szász theorem for integer exponents](../../../../approximation-theory/polynomial-approximation-and-interpolation/muntz-szasz-nat.md): uniform density for integer exponents; the sensor exponents need not be integers.
- [Müntz–Szász theorem in $L^1[0,1]$: non-density for a convergent reciprocal series](../../../../approximation-theory/polynomial-approximation-and-interpolation/muntz-szasz-non-density-in-l1.md): non-density in the convergent case in a different norm; here the Hilbert residual also preserves the center measurement and separates a specified missing sensor.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the one-dimensional Gaussian and the heat convolution. The weighted age-to-moment map, spacing criterion for real exponents and finite measures, distinct positive histories with identical sparse readings, and the sharp finite-sensor prediction result are deductions here.
