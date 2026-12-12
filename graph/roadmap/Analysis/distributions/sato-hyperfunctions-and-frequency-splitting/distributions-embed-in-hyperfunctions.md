# Distributions embed in hyperfunctions

For each open $I\subseteq\mathbb{R}$ there is an injective $\mathbb{C}$-linear map $\iota_I:\mathcal{D}'(I)\to\mathcal{B}(I)$ from complex-valued distributions to hyperfunctions on $I$. The maps $\iota_I$ commute with differentiation and with restriction to smaller open sets, and on compactly supported distributions they are given by the Cauchy transform.

For $T\in\mathcal{E}'(\mathbb{R})$, a distribution on $\mathbb{R}$ with compact support $\operatorname{supp}T$, and for $z\in\mathbb{C}\setminus\operatorname{supp}T$, choose $\chi\in C_c^\infty(\mathbb{R})$ with $\chi=1$ on a neighborhood of $\operatorname{supp}T$ and $z\notin\operatorname{supp}\chi$, and set

$$
\widehat{T}(z)=\frac{1}{2\pi i}\Bigl\langle T_t,\frac{\chi(t)}{t-z}\Bigr\rangle .
$$

The value does not depend on $\chi$, and $\widehat{T}$ is holomorphic on $\mathbb{C}\setminus\operatorname{supp}T$, which contains $\mathbb{C}\setminus\mathbb{R}$. With $\mathcal{B}(\mathbb{R})=\mathcal{O}(\mathbb{C}\setminus\mathbb{R})/\mathcal{O}(\mathbb{C})$ and $\rho_{I,J}$ the restriction maps of the hyperfunction sheaf, the theorem states that there is exactly one family of $\mathbb{C}$-linear maps $\iota_I:\mathcal{D}'(I)\to\mathcal{B}(I)$, one for each open $I\subseteq\mathbb{R}$, such that:

1. $\rho_{I,J}\circ\iota_I=\iota_J\circ(\,\cdot\,)|_J$ for all open $J\subseteq I$, where $T|_J$ is the restriction of the distribution $T$ to $J$;
2. $\iota_I(T|_I)=\rho_{\mathbb{R},I}\bigl[\widehat{T}|_{\mathbb{C}\setminus\mathbb{R}}\bigr]$ for every $T\in\mathcal{E}'(\mathbb{R})$ and every open $I\subseteq\mathbb{R}$.

Each $\iota_I$ is injective, and $\iota_I(T')=D\,\iota_I(T)$ for every $T\in\mathcal{D}'(I)$, where $T'$ is the distributional derivative and $D[F]=[F']$. For the Dirac distribution $\delta$ at $0$, $\widehat{\delta}(z)=-\frac{1}{2\pi iz}$, so in boundary-value notation $\delta(x)=-\frac{1}{2\pi i}\bigl((x+i0)^{-1}-(x-i0)^{-1}\bigr)$ and

$$
\iota_{\mathbb{R}}(\delta)=\Bigl[-\frac{1}{2\pi iz}\Bigr].
$$

## Depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [Hyperfunctions form a flabby sheaf on the real line](hyperfunction-sheaf-and-flabbiness.md)
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Hyperfunctions form a flabby sheaf on the real line](hyperfunction-sheaf-and-flabbiness.md)
- [Neighborhood independence of hyperfunctions](hyperfunction-neighborhood-independence.md)
- [Compactly supported distributions and finite order](../oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Related topics

- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md) — the boundary values of $1/z$ from the two half-planes, whose difference is $-2\pi i\delta$.

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (hyperfunctions in one variable).
- Akira Kaneko, *Introduction to Hyperfunctions*, Mathematics and Its Applications (Japanese Series), Kluwer Academic Publishers, 1988.
- Mitsuo Morimoto, *An Introduction to Sato's Hyperfunctions*, Translations of Mathematical Monographs 129, American Mathematical Society, 1993.
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §9.7.
