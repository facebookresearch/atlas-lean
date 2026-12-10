# Incommensurate linear stability criterion

This page gives a test for the asymptotic stability of the zero solution of a linear Caputo fractional system whose rational orders may differ between components. The test uses the roots of a pseudo-polynomial characteristic equation.

**Fractional calculus.** For $0 < \alpha < 1$ the Caputo derivative is ${}^C D^\alpha_{t_0,t}f(t) = \frac{1}{\Gamma(1-\alpha)}\int_{t_0}^t (t-s)^{-\alpha}f'(s)\,ds$, with $\Gamma$ the Gamma function, and for $\alpha = 1$ it is the ordinary derivative. A system ${}^C D^{\alpha}x = f(t,x)$ with order vector $\alpha = (\alpha_1,\dots,\alpha_n)$ is *commensurate* if all $\alpha_i$ are equal and *incommensurate* otherwise.

**Setting.** Consider ${}^C D^\alpha_{0,t}x = Ax$ with $x(t) \in \mathbb{R}^n$, $A \in \mathbb{R}^{n\times n}$ and rational orders $\alpha_i = n_i/d_i \in (0,1]$ in lowest terms. Here $n_i$ and $d_i$ are positive integers with no common factor, so $d_i$ is the denominator of $\alpha_i$. Let $M$ be the least common multiple of the denominators $d_1,\dots,d_n$. Each $d_i$ divides $M$, so each $M\alpha_i$ is a positive integer and $\lambda^{M\alpha_i}$ is an integer power of the complex variable $\lambda$. For a nonzero complex number $\lambda$, $\arg\lambda \in (-\pi,\pi]$ is its principal argument, and $\lambda_i(A)$ denotes the eigenvalues of $A$.

**Lemma.** If every root $\lambda$ of
$$\det\big(\operatorname{diag}(\lambda^{M\alpha_1},\dots,\lambda^{M\alpha_n}) - A\big) = 0$$
satisfies $|\arg\lambda| > \pi/(2M)$, then the zero solution is globally asymptotically stable. In the commensurate case $\alpha_i = \alpha$ this reduces to Matignon's condition $|\arg\lambda_i(A)| > \alpha\pi/2$ on the eigenvalues of $A$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The incommensurate criterion follows by substituting $s = \lambda^M$, which maps the stability sector of each fractional order to a common sector for the integer-order pseudo-polynomial.

## Sources

- W. Ma, Y. Zhao, L. Guo, Y. Chen, "Qualitative and quantitative analysis of the COVID-19 pandemic by a two-side fractional-order compartmental model", ISA Transactions (2022), Lemma 1 (commensurate case: Lemma 2), <https://doi.org/10.1016/j.isatra.2022.01.008>, PMCID PMC8753533.
