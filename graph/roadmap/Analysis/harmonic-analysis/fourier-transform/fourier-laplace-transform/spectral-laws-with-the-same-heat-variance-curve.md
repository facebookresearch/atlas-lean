# Spectral laws with the same heat variance curve

For a compactly supported probability law $\mu$ on $\mathbb R$ let $L_\mu(t)=\int e^{-tx}\,d\mu(x)$ and let

$$V_\mu(t)=L_\mu(2t)-L_\mu(t)^2,\qquad t>0.$$

This is the variance of the observable $e^{-tA}$ in a unit state with energy law $\mu$. The record is the **absolute variance** as a function of time, not the mean, the variance divided by the squared mean, or a normalized orbit overlap. It concerns only the spectrum seen in that state.

There is an exact description of **all pairs with equal records**. Given their midpoint probability $\rho=(\mu+\nu)/2$, let $X_1,X_2,\ldots$ be independent with common law $\rho$, and let $Q_\rho$ be the law of $\sum_{j\ge1}2^{-j}X_j$. Denote its distributional derivative by $DQ_\rho$, meaning $\langle DQ_\rho,\phi\rangle=-\int\phi'\,dQ_\rho$ for smooth compactly supported tests. The ordered pairs with midpoint $\rho$ and equal variance curves are precisely

$$\mu=\rho+cDQ_\rho,\qquad \nu=\rho-cDQ_\rho.$$

The parameter $c$ is real. Zero always works. For $c\ne0$ the necessary and sufficient condition is that $DQ_\rho$ be a finite signed measure and $|c|\,|DQ_\rho|\le\rho$ as measures. In particular a nonidentical partner with this midpoint exists exactly when $DQ_\rho=h\rho$ for a real essentially bounded $h$; the parameter interval is then $|c|\le1/\|h\|_\infty$. This is a **pairwise** parameterization; changing $c$ at a fixed midpoint need not preserve the common numerical curve across different pairs. One extra measurement, the mean energy, determines a compact law uniquely together with its variance curve, even without knowing a midpoint.

If both laws have finite support and are distinct, the only possibility is an exchange of the two probabilities on a common pair of distinct energy sites, allowing weights zero and one. In particular distinct point masses all have the same zero record. This discrete classification does not extend to general compact laws: the uniform midpoint on $[0,1]$ admits distinct partners with bounded, strictly positive densities there.

## Depends on

- [Fourier–Laplace transform](fourier-laplace.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Hausdorff moment determinacy on [0, 1]](../../integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)

## Expansion

A good expansion links:

- the equal-record equation $D(2t)=2M(t)D(t)$ for half the difference and the midpoint of two laws, and its solution $D(t)=ct\,L_{Q_\rho}(t)$ by dyadic iteration;
- the Laplace transform of the distributional derivative of a compactly supported measure, $\langle DQ,e^{-tx}\rangle=t\,L_Q(t)$, and the identification of a compactly supported signed measure from its transform through polynomial approximation;
- the distributional derivative of a measure, the total variation of a signed measure and the Radon–Nikodym theorem for finite signed measures;
- the moment recursion that recovers all moments of a compact law from its mean and the derivatives of its variance curve at zero;
- the leading-exponent asymptotics of a finite exponential sum as $t\to\pm\infty$;
- the Lipschitz density of $Q_\rho$ for the uniform law on $[0,1]$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for the state expectation and variance; §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and norm identity.
- The main result is derived here.
