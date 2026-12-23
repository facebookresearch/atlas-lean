# The spherical moment obstruction to homogeneous extension across the origin

Let $n\ge1$, $m\ge0$ be integers and let $\Omega$ be integrable on the unit sphere $S^{n-1}$ for surface measure $dS$ (counting measure on the two points of $S^0$). The locally integrable kernel on the punctured space

$$
 K(x)=|x|^{-n-m}\Omega(x/|x|)
$$

extends to a distribution on all of $\mathbb R^n$ homogeneous of degree $-n-m$ **if and only if** $\int_{S^{n-1}}\Omega(\theta)\theta^\alpha\,dS(\theta)=0$ for every multi-index $\alpha$ of total degree $m$. No lower-degree moment cancellation is required.

For $\varphi\in C_c^\infty(\mathbb R^n)$ set $g(r)=\int_{S^{n-1}}\Omega(\theta)\varphi(r\theta)\,dS(\theta)$ and $A_k(\varphi)=g^{(k)}(0)/k!$. An extension, with its lower-order terms fixed to remove power-law dilation errors, is

$$
 T(\varphi)=\int_0^\infty\frac{g(r)-\mathbf1_{(0,1)}(r)\sum_{k=0}^m r^k A_k(\varphi)}{r^{m+1}}\,dr
       +\sum_{k=0}^{m-1}\frac{A_k(\varphi)}{k-m}.
$$

The last sum is empty at $m=0$. For $\lambda>0$ the exact identity is

$$
 T(\varphi(\lambda\,\cdot))=\lambda^m\big[T(\varphi)-\log(\lambda) A_m(\varphi)\big],\qquad
 A_m=(-1)^m\sum_{|\alpha|=m}\frac{\int_{S^{n-1}}\Omega(\theta)\theta^\alpha\,dS(\theta)}{\alpha!}\,\partial^\alpha\delta_0.
$$

The minus sign is for dilating the **test function** by $\lambda$.

## Depends on

- [Convergence of test functions](spaces-of-test-functions/convergence-of-test-functions.md): a distribution is a continuous linear functional on the test functions. An extension must agree with integration against $K$ on every test supported away from zero.
- [Evaluation of the continuous test-function pullback](test-function-pullbacks/affine-precomp-clm-apply-2.md): write $\varphi_\lambda(x)=\varphi(\lambda x)$. With the distributional convention $T(\lambda\,\cdot)(\varphi)=\lambda^{-n}T(\varphi_{1/\lambda})$, homogeneity of degree $-n-m$ is exactly $T(\varphi_\lambda)=\lambda^m T(\varphi)$. For an ordinary kernel the Jacobian under $y=\lambda x$ gives this same convention. In particular $\delta_0(\varphi_\lambda)=\varphi(0)$, so $\delta_0(\lambda\,\cdot)=\lambda^{-n}\delta_0$.

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): apply Taylor’s estimate to $r\mapsto\varphi(r\theta)$ on $[0,1]$, to real and imaginary parts if needed. Directional derivatives through order $m+1$ are bounded uniformly in unit $\theta$ by a constant times the largest corresponding Cartesian derivative bound. Integration against $|\Omega|$ controls the remainder by $C r^{m+1}\|\Omega\|_1\max_{|\alpha|=m+1}\|\partial^\alpha\varphi\|_\infty$. Differentiation under the angular integral is justified by these same derivative bounds. Thus the subtracted integrand is absolutely integrable at zero; for tests supported in a fixed ball of radius $R\ge1$, the integral over $1\le r\le R$ is bounded by $\|\Omega\|_1\|\varphi\|_\infty\int_1^R r^{-m-1}dr$. The finite jet terms are bounded by derivatives at zero. These estimates prove linearity and continuity on every fixed-support test space, hence define a distribution. For tests supported off zero all jets vanish; polar integration, with volume element $r^{n-1}dr\,dS$, gives exactly $\int K\varphi$. In dimension one the same calculation is the sum of the integrals on the two half-lines.
- [The full derivative of a distribution](distributional-derivatives/exists-fderiv-distribution.md): the multinomial expansion of the $m$th directional derivative gives $A_m(\varphi)=\sum_{|\alpha|=m}(\int\Omega\theta^\alpha\,dS)\partial^\alpha\varphi(0)/\alpha!$. Each distributional differentiation transfers to the test with a minus sign, so $\partial^\alpha\delta_0(\varphi)=(-1)^m\partial^\alpha\varphi(0)$, proving the formula. For the dilation calculation denote just the integral in $T$ by $F$. The angular average for $\varphi_\lambda$ is $g(\lambda r)$ and its $k$th coefficient is $\lambda^k A_k(\varphi)$. After changing variables, the subtracted Taylor polynomial has cutoff at $\lambda$ instead of one. Consequently $F(\varphi_\lambda)-\lambda^m F(\varphi)=-\lambda^m\sum_{k=0}^m A_k(\varphi)\int_1^\lambda s^{k-m-1}ds$, with oriented integration for $\lambda<1$. For $k<m$ the integral is $(\lambda^{k-m}-1)/(k-m)$, giving exactly the negative of the dilation difference of the added $k$th jet term. For $k=m$ it is $\log\lambda$. This proves the displayed identity and sufficiency when all degree-$m$ moments vanish.
- [Compactly supported distributions and finite order](oscillatory-integrals-and-kernels/compactly-supported-distributions.md): if $S$ is any other extension, $C=S-T$ vanishes on every test that vanishes near zero, since that test is supported off the origin. In particular its values depend only on the test near zero; no classification of all such $C$ is needed.
- [Smooth partitions of unity subordinate to a finite open cover](test-function-partition-of-unity.md): for necessity fix $|\alpha|=m$ and let $\varphi(x)=\chi(x)x^\alpha$ where a smooth compactly supported cutoff $\chi$ is one on a ball about the origin (use the single-set partition on a closed ball inside a larger open ball). For any $\lambda>0$, the function $\varphi_\lambda-\lambda^m\varphi$ is zero near the origin. Hence every correction $C$ as above has zero dilation difference on this test. If $S$ were homogeneous, $T$ would consequently have zero dilation difference on it too. Choosing any $\lambda\ne1$ in the proved formula forces $A_m(\varphi)=\int\Omega(\theta)\theta^\alpha dS(\theta)=0$. This isolates each moment separately, ruling out cancellation of a nonzero logarithmic defect by any distribution supported at zero.

## Related topics

- [Existence of the Cauchy principal value of $\varphi(x)/x$](cauchy-principal-value-exists.md): treats the one-dimensional odd principal-value kernel; here the cancellation condition is determined for every resonant degree and arbitrary integrable angular data.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=343), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.1.3, Definition 11.1.7, (11.1.8), printed p. 333, for the linear change-of-variables convention. Checking that convention on ordinary functions and the Dirac mass is posed as an exercise in Exercise 11.1.3(a)–(b), printed p. 333; checking the first derivative of a point mass on tests is posed as an exercise in Exercise 11.1.4(b), printed p. 334. The finite part, its lower-order corrections, the degree-$m$ moment criterion and the nonremovable logarithmic defect are deductions here.
