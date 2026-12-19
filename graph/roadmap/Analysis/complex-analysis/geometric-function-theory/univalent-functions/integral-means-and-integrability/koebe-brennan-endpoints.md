# Koebe-map witnesses for the four Brennan endpoints

Let $k(z)=z/(1-z)^2$ on the open unit disk $\mathbb D$, $W=k(\mathbb D)$ and $g$ its inverse on $W$. The assertion includes that $k$ is holomorphic and injective on $\mathbb D$, with $k(0)=0$ and $k'(0)=1$. The nonnegative Lebesgue-area integrals of $|k'|^{-2}$ and $|k'|^{2/3}$ on $\mathbb D$ are both infinite. On $W$, neither $|g'|^4$ nor $|g'|^{4/3}$ is Lebesgue-area integrable. The inverse, as a function on the domain $W$, is the inverse induced by $k$ restricted to $\mathbb D$; values outside $W$ do not matter.

## Depends on

- [Open unit disk](../../riemann-mapping-theorem/unit-disk.md).
- [Normalized univalent functions](../hadamard-products-of-univalent-functions/class-s.md).

## Proof depends on

The forward estimates use the simple zero at $-1$ and order-three pole at $1$ in $k'(z)=(1+z)/(1-z)^3$, both approached within the disk. The inverse estimates use conformal change of variables.
- [Boundary zero and pole of the Koebe derivative](koebe-derivative-boundary-orders.md)

## Expansion

Check normalization and injectivity using the explicit rational map. Prove logarithmic divergence on an interior sector at each of the two boundary points, then transfer the exponents $t=2-s$ to the inverse with the Jacobian $|k'|^2$. Keep the four endpoint obligations distinct within the common sharpness witness.

The boundary zero and pole of the Koebe derivative give the divergence of $|k'|^{-2}$ on an interior sector at $-1$ and of $|k'|^{2/3}$ on an interior sector at $1$ (Hedenmalm and Shimorin, Section 1, derivative formula immediately after (1.1)); the change of variables with Jacobian $|k'|^2$ transfers these to the inverse divergences at exponents $4$ and $4/3$, respectively (Bertilsson, Section 1.1, (1.14)).

## Sources

- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Section 1.1, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>: "By a change of variables (1.13) can be written in terms of $f=\varphi^{-1}$: $\iint_{\mathbb D}|f'|^{2-q}\,dA<\infty$. (1.14) When $f$ is a Koebe function, and $q\le\frac43$ or $q\ge4$, this integral diverges."
- H. Hedenmalm and S. Shimorin, "Weighted Bergman spaces and the integral means spectrum of conformal mappings", Duke Mathematical Journal 127(2) (2005), 341–393, Section 1, <https://doi.org/10.1215/s0012-7094-04-12725-3>: of the Koebe function $\kappa(z)=z/(1-z)^2$, "this function is in $\mathcal S$ and maps the disk onto the plane minus the slit $]-\infty,-1/4]$".
