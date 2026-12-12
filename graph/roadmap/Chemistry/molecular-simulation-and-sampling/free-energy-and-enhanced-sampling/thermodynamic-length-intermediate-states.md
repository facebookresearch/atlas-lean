# Optimal Intermediate States via Thermodynamic Length

When a free-energy difference is estimated by summing independent estimates over a chain of intermediate states, the leading-order total variance is minimized by spacing the states equally in thermodynamic length, giving a minimal variance proportional to the squared length divided by the number of stages.

Let $(X,m)$ be a measure space, $\beta>0$, and $U_\lambda$, $\lambda\in[0,1]$, a family of potentials with densities $p_\lambda=e^{-\beta U_\lambda}/Z(\lambda)$ that is regular enough that the Fisher information $g(\lambda)=\beta^2\operatorname{Var}_{p_\lambda}(\partial_\lambda U_\lambda)$ is continuous and positive and the chi-square divergence satisfies $\chi^2(p_{\lambda+h}\,\|\,p_\lambda)=\int(p_{\lambda+h}/p_\lambda-1)^2p_\lambda\,dm=g(\lambda)h^2+o(h^2)$ uniformly in $\lambda$. The thermodynamic length is

$$
\mathcal L=\int_0^1\sqrt{g(\lambda)}\,d\lambda=\beta\int_0^1\sqrt{\operatorname{Var}_\lambda(\partial_\lambda U_\lambda)}\,d\lambda .
$$

For a schedule $0=\lambda_0 < \lambda_1 < \dots < \lambda_K=1$ let $\ell_k=\int_{\lambda_{k-1}}^{\lambda_k}\sqrt g\,d\lambda$. Stage $k$ is estimated by one-sided exponential averaging, $\beta\widehat{\Delta F}_k=-\log\big(n^{-1}\sum_{r=1}^ne^{-\beta(U_{\lambda_k}-U_{\lambda_{k-1}})(x_r)}\big)$ with $n$ independent samples from $p_{\lambda_{k-1}}$, stages independent, and $\widehat{\Delta F}=\sum_k\widehat{\Delta F}_k$.

(a) For every schedule, $\sum_{k=1}^K\ell_k^2\ge\mathcal L^2/K$, with equality if and only if $\ell_k=\mathcal L/K$ for all $k$.

(b) The asymptotic variance of stage $k$ is $\lim_{n\to\infty}n\operatorname{Var}(\beta\widehat{\Delta F}_k)=\chi^2(p_{\lambda_k}\,\|\,p_{\lambda_{k-1}})=\ell_k^2+o(\ell_k^2)$ as the mesh $\max_k(\lambda_k-\lambda_{k-1})$ tends to $0$. Consequently the leading-order total variance $\sum_k\chi^2(p_{\lambda_k}\|p_{\lambda_{k-1}})$ is at least $\mathcal L^2/K+o(1/K)$ over schedules with mesh $O(1/K)$, and equal thermodynamic-length spacing attains $\mathcal L^2/K+o(1/K)$.

More generally, if each stage estimator has asymptotic variance $c\,\ell_k^2+o(\ell_k^2)$ for a constant $c>0$, as for BAR stages, the same equal-length schedule is optimal at leading order with minimal value $c\,\mathcal L^2/K$.

## Context

Choosing where to place intermediate alchemical states is a central practical question in free-energy perturbation and replica-exchange simulations; thermodynamic length gives an explicit, computable optimal schedule and shows that the irreducible cost is set by the total length of the path.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is the Cauchy-Schwarz inequality $\big(\sum_k\ell_k\big)^2\le K\sum_k\ell_k^2$ with $\sum_k\ell_k=\mathcal L$. For (b), the delta method applied to the logarithm of a sample mean of the likelihood-ratio variable $e^{-\beta\Delta U}=(Z(\lambda_k)/Z(\lambda_{k-1}))\,p_{\lambda_k}/p_{\lambda_{k-1}}$ gives asymptotic variance equal to its squared coefficient of variation, which is the chi-square divergence. The local expansion of the chi-square divergence by the Fisher information, uniform in $\lambda$, together with $\ell_k=\sqrt{g(\lambda_{k-1})}\,(\lambda_k-\lambda_{k-1})(1+o(1))$ from continuity of $g$, gives $\chi^2_k=\ell_k^2(1+o(1))$; summing $K$ error terms of size $o(1/K^2)$ gives $o(1/K)$. The prerequisites are the delta method, the Fisher-information expansion of $f$-divergences under regularity conditions, and uniform continuity on $[0,1]$.

## Sources

- D. K. Shenfeld, H. Xu, M. P. Eastwood, R. O. Dror, D. E. Shaw, Minimizing thermodynamic length to select intermediate states for free-energy calculations and replica-exchange simulations, Phys. Rev. E 80 (2009) 046705. [doi:10.1103/PhysRevE.80.046705](https://doi.org/10.1103/PhysRevE.80.046705)
- G. E. Crooks, Measuring thermodynamic length, Phys. Rev. Lett. 99 (2007) 100602. [doi:10.1103/PhysRevLett.99.100602](https://doi.org/10.1103/PhysRevLett.99.100602)
