# Precision-matrix estimation via local covariance plasticity from free energy

Minimizing the hierarchical Gaussian free energy over a layer's positive definite noise covariance matrix yields a unique global minimizer equal to the empirical prediction-error covariance, reached by a local Hebbian outer-product update with linear decay.

**Theorem.** Fix a layer $\ell$ of a hierarchical Gaussian generative model and let $e^{(1)}, \dots, e^{(M)} \in \mathbb{R}^d$ ($M \ge 1$) be raw prediction errors $e^{(m)} = \mu_\ell^{(m)} - \hat{\mu}_\ell^{(m)}$ whose empirical second-moment matrix $S_e = \frac{1}{M}\sum_{m=1}^M e^{(m)}(e^{(m)})^\top$ is strictly positive definite ($S_e \succ 0$). Consider the average layer free energy as a function of the symmetric positive definite covariance $\Sigma \in \mathrm{Sym}_d^+(\mathbb{R})$ (precision $\Pi = \Sigma^{-1}$):

$$
\bar{\mathcal{E}}(\Sigma) = \frac{1}{2}\operatorname{tr}(\Sigma^{-1} S_e) + \frac{1}{2}\ln\det(2\pi\Sigma).
$$

1. The matrix gradient with respect to $\Sigma$ is

    $$
    \nabla_\Sigma \bar{\mathcal{E}}(\Sigma) = \frac{1}{2}\bigl(\Sigma^{-1} - \Sigma^{-1} S_e \Sigma^{-1}\bigr) = \frac{1}{2}\left(\Pi - \frac{1}{M}\sum_{m=1}^M \varepsilon^{(m)}(\varepsilon^{(m)})^\top\right),
    $$

    where $\varepsilon^{(m)} = \Pi e^{(m)}$ are the precision-weighted errors.

2. Consequently, $\Sigma^* = S_e$ (equivalently $\Pi^* = S_e^{-1}$) is the unique global minimizer of $\bar{\mathcal{E}}$ on $\mathrm{Sym}_d^+(\mathbb{R})$. Preconditioning by $2\Sigma(\cdot)\Sigma$ turns the batch descent step into $\Delta \Sigma = \eta(S_e - \Sigma)$, whose per-sample online realization $\Delta \Sigma = \eta(e e^\top - \Sigma)$ is a local Hebbian covariance update with linear weight decay whose expected fixed point is $S_e$.

**Derivation.** Using $d(\ln\det\Sigma) = \operatorname{tr}(\Sigma^{-1}d\Sigma)$ and $d(\Sigma^{-1}) = -\Sigma^{-1}(d\Sigma)\Sigma^{-1}$ gives $\nabla_\Sigma\bar{\mathcal{E}}$. Changing variables to $\Pi = \Sigma^{-1} \succ 0$ turns $\bar{\mathcal{E}}$ into

$$
\bar{\mathcal{E}}(\Pi) = \frac{1}{2}\operatorname{tr}(\Pi S_e) - \frac{1}{2}\ln\det\Pi + \frac{d}{2}\ln(2\pi),
$$

which is strictly convex on $\mathrm{Sym}_d^+(\mathbb{R})$, so the unique critical point $\Pi^* = S_e^{-1}$ is the unique global minimizer.

## Depends on

- [Laplace approximation to variational free energy and optimal posterior covariance](laplace-approximation-to-variational-free-energy.md)
- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)

## Proof depends on

- [Laplace approximation to variational free energy and optimal posterior covariance](laplace-approximation-to-variational-free-energy.md)
- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)

## Sources

- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211, §4.1 Eqs. (48)–(49) & §5.2 Eqs. (67)–(73). <https://doi.org/10.1016/j.jmp.2015.11.003>
- K. Friston, "A theory of cortical responses," *Philosophical Transactions of the Royal Society B* 360(1456) (2005), 815–836. <https://doi.org/10.1098/rstb.2005.1622>
