# Exact PEP linear convergence rate of ADMM

When $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ ($0 < \mu < L < \infty$), $g \in \mathcal{F}_{0, \infty}(\mathbb{R}^m)$, and $A \in \mathbb{R}^{p \times n}$ has full row rank, ADMM with penalty $\rho > 0$ contracts linearly in the dual Douglas–Rachford variable at rate $\max\bigl((1 + \rho\mu_d)^{-1},\, \rho L_d (1 + \rho L_d)^{-1}\bigr)$, which is tight when $B$ is surjective.

Let $0 < \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$, let $g \in \mathcal{F}_{0, \infty}(\mathbb{R}^m)$, let $A \in \mathbb{R}^{p \times n}$ have full row rank ($\sigma_{\min}(A) > 0$), $B \in \mathbb{R}^{p \times m}$, $c \in \mathbb{R}^p$, and $\rho > 0$, and assume a primal-dual optimal solution exists.

By convex-conjugate duality between strong convexity and smoothness, $f^* \in \mathcal{F}_{1/L, 1/\mu}(\mathbb{R}^n)$, and composing with $-A^\top$ gives $d_1(y) := f^*(-A^\top y) \in \mathcal{F}_{\mu_d, L_d}(\mathbb{R}^p)$ with

$$
\mu_d := \frac{\sigma_{\min}(A)^2}{L} > 0, \qquad L_d := \frac{\sigma_{\max}(A)^2}{\mu} < \infty.
$$

Applying the tight Douglas–Rachford PEP contraction theorem to the dual equivalence $w^{k+1} = T_{\text{DR}}(w^k)$ (with $w^k = y^k + \rho(B z^k - c)$) certifies linear convergence of the ADMM auxiliary sequence $(w^k)$ to a fixed point $w^\star$ at rate

$$
\|w^{k+1} - w^\star\| \le \max\!\left(\frac{1}{1 + \rho \mu_d},\; \frac{\rho L_d}{1 + \rho L_d}\right) \|w^k - w^\star\|,
$$

which is minimized at $\rho^\star = 1/\sqrt{\mu_d L_d} = \frac{\sqrt{\mu L}}{\sigma_{\min}(A)\sigma_{\max}(A)}$ with optimal factor $\frac{\sqrt{L_d}}{\sqrt{L_d} + \sqrt{\mu_d}} = \frac{\kappa(A)\sqrt{L/\mu}}{\kappa(A)\sqrt{L/\mu} + 1}$, where $\kappa(A) = \sigma_{\max}(A)/\sigma_{\min}(A)$. When $B$ is surjective (for example in the standard consensus form $B = -I_p$), varying $g \in \mathcal{F}_{0, \infty}(\mathbb{R}^m)$ allows $\partial d_2$ to realize both extremal operators $0$ and $N_{\{0\}}$, so the upper bound is tight.

## Depends on

- [Equivalence of ADMM and dual Douglas–Rachford splitting](admm-as-dual-douglas-rachford-splitting.md)
- [Tight PEP contraction factor of Douglas–Rachford splitting](tight-douglas-rachford-pep-contraction-rate.md)
- [Fenchel–Moreau theorem](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)

## Proof depends on

- [Equivalence of ADMM and dual Douglas–Rachford splitting](admm-as-dual-douglas-rachford-splitting.md)
- [Tight PEP contraction factor of Douglas–Rachford splitting](tight-douglas-rachford-pep-contraction-rate.md)
- [Fenchel conjugate](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)

## Sources

- P. Giselsson and S. Boyd, "Linear convergence and metric selection for Douglas–Rachford splitting and ADMM," *IEEE Transactions on Automatic Control* 62(2):532–544, 2017, Theorem 2 and Section V, [doi:10.1109/TAC.2016.2564160](https://doi.org/10.1109/TAC.2016.2564160).
- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Section 4, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
