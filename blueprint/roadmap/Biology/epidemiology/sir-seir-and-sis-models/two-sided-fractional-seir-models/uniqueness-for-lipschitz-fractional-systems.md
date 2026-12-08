# Uniqueness for Lipschitz fractional systems

This page asks when an initial-value problem for a Caputo fractional system, commensurate or incommensurate, has exactly one solution.

**Fractional calculus.** For $0 < \alpha < 1$ the Caputo derivative is ${}^C D^\alpha_{t_0,t}f(t) = \frac{1}{\Gamma(1-\alpha)}\int_{t_0}^t (t-s)^{-\alpha}f'(s)\,ds$, with $\Gamma$ the Gamma function. For an order vector $\alpha = (\alpha_1,\dots,\alpha_n)$, the system ${}^C D^{\alpha}x = f(t,x)$ means ${}^C D^{\alpha_i}_{t_0,t}x_i = f_i(t,x)$ for each $i$. Here $x(t) \in \mathbb{R}^n$, $t \ge t_0$, and $x(t_0) = x_0$ is the initial value. The function $f$ is Lipschitz in $x$ if there is a constant $L$ with $\|f(t,x)-f(t,y)\| \le L\|x-y\|$ for all $t$, $x$ and $y$.

**Lemma.** Let each $\alpha_i \in (0,1)$, and consider the system ${}^C D^{\alpha}x = f(t,x)$ with initial value $x(t_0) = x_0$; if $f$ is continuous and Lipschitz in $x$ it has a unique solution.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Ma, Y. Zhao, L. Guo, Y. Chen, "Qualitative and quantitative analysis of the COVID-19 pandemic by a two-side fractional-order compartmental model", ISA Transactions (2022), Lemma 3, <https://doi.org/10.1016/j.isatra.2022.01.008>, PMCID PMC8753533.
