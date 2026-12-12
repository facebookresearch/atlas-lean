# Only constant bounded stationary states for the nonlocal Fisher–KPP equation with small nonlocality

The stationary **nonlocal Fisher–KPP equation** on $\mathbb R^d$, with a kernel $\phi$ and a parameter $\mu$, is

$$0=\Delta u+\mu u(1-\phi*u),\qquad x\in\mathbb R^d.$$

Its rescaled form is $0=\Delta u+u(1-\phi_\sigma*u)$, where $\phi_\sigma(x)=\sigma^{-d}\phi(x/\sigma)$ for $\sigma>0$, and at $\sigma=0$ the term $\phi_\sigma*u$ is $u$ itself.

**Theorem.** Assume (A): $\phi\in L^1(\mathbb R^d)$, $\phi\ge0$, $\int_{\mathbb R^d}\phi=1$. For every $K>1$ there is $\sigma_0>0$ (and $\mu_0>0$) such that, for $\sigma\in[0,\sigma_0]$ (respectively $\mu\in(0,\mu_0]$), the only nonnegative bounded classical solutions $u\in C^2_b(\mathbb R^d)$ with $\|u\|_{C^2_b}\le K$ of the rescaled (respectively the original) stationary equation are $u\equiv0$ and $u\equiv1$. Here $\|u\|_{C^2_b}\le K$ means that $u$ is $C^2$ and $|u(x)|$, $\|Du(x)\|$ and $\|D^2u(x)\|$ (operator norms) are each at most $K$ for every $x$.

## Sources

- Franz Achleitner, Christian Kuehn, "On Bounded Positive Stationary Solutions for a Nonlocal Fisher-KPP Equation", arXiv:1307.3480v4 (2014), assumption (A), equations (3), (5) and (6), Theorem 2.1 (Theorem 1.1 there is the d = 1 result of Berestycki et al.); published in Nonlinear Anal. 112 (2015) 15–29, <https://doi.org/10.1016/j.na.2014.09.004>.
