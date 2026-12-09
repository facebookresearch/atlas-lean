# Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$

The Littlewood–Paley decomposition resolves any tempered distribution $f \in \mathcal{S}'$ into frequency-localized dyadic blocks $\Delta_j f$ ($j \ge -1$), defining the scale of Besov spaces $B^s_{p,q}$ and Zygmund–Hölder spaces $\mathcal{C}^s = B^s_{\infty, \infty}$.

Let $M$ be either $\mathbb{R}^d$ or the flat torus $\mathbb{T}^d$ ($d \ge 1$). A **dyadic partition of unity** consists of radial smooth functions $\chi, \rho \in C^\infty_c(\mathbb{R}^d)$ with $\operatorname{supp} \chi \subset B(0, 4/3)$ and $\operatorname{supp} \rho \subset \{\xi \in \mathbb{R}^d : 3/4 \le |\xi| \le 8/3\}$ such that $\chi(\xi) + \sum_{j=0}^\infty \rho(2^{-j} \xi) = 1$ for all $\xi \in \mathbb{R}^d$ and $\operatorname{supp} \rho(2^{-j}\cdot) \cap \operatorname{supp} \rho(2^{-k}\cdot) = \emptyset$ whenever $|j - k| \ge 2$.

For a tempered distribution $f \in \mathcal{S}'(M)$, define the **Littlewood–Paley blocks** by Fourier multipliers $\Delta_{-1} f := \mathcal{F}^{-1}(\chi \hat{f})$ and $\Delta_j f := \mathcal{F}^{-1}(\rho(2^{-j}\cdot) \hat{f})$ for $j \ge 0$ (using Fourier series on $\mathbb{T}^d$), together with the low-frequency cutoffs $S_j f := \sum_{k=-1}^{j-1} \Delta_k f$.

For $s \in \mathbb{R}$ and $p, q \in [1, \infty]$, the **inhomogeneous Besov space** $B^s_{p, q}(M)$ consists of all $f \in \mathcal{S}'(M)$ with finite norm

$$
\|f\|_{B^s_{p, q}} := \left\| \bigl(2^{j s} \|\Delta_j f\|_{L^p(M)}\bigr)_{j \ge -1} \right\|_{\ell^q}.
$$

In singular SPDEs, the **Hölder–Besov spaces** $\mathcal{C}^s(M) := B^s_{\infty, \infty}(M)$ with norm $\|f\|_{\mathcal{C}^s} = \sup_{j \ge -1} 2^{j s} \|\Delta_j f\|_{L^\infty}$ generalize classical Hölder spaces to all negative and positive regularities $s \in \mathbb{R}$ (coinciding with $C^s(M)$ for $s \in (0, \infty) \setminus \mathbb{N}$).

## Depends on

- [Paley–Wiener–Schwartz theorem](../../../../Analysis/distributions/oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [Paley–Wiener–Schwartz theorem](../../../../Analysis/distributions/oscillatory-integrals-and-kernels/paley-wiener-schwartz-theorem.md)
- [The full derivative of a distribution](../../../../Analysis/distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Sources

- H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer (2011), Chapter 2, Sections 2.2 and 2.7, [Springer](https://doi.org/10.1007/978-3-642-16830-7).
- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Appendix A.1, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
