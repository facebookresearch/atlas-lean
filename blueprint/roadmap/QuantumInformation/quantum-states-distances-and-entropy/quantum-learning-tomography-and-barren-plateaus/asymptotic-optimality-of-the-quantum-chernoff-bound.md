# Asymptotic optimality of the quantum Chernoff bound

For non-orthogonal $\rho$ and $\sigma$, the minimum symmetric error probability of distinguishing $\rho^{\otimes n}$ from $\sigma^{\otimes n}$ decays at the exact rate $-\ln \inf_{s \in (0,1)} \operatorname{Tr}(\rho^s\sigma^{1-s})$.

Let $\rho$ and $\sigma$ be density operators on a positive finite-dimensional complex Hilbert space $\mathcal{H}$, and let $\pi_0, \pi_1 > 0$ ($\pi_0 + \pi_1 = 1$) be fixed prior probabilities. By the Holevo–Helstrom theorem, the minimum symmetric error probability for distinguishing $\rho^{\otimes n}$ from $\sigma^{\otimes n}$ over all two-outcome POVMs on $\mathcal{H}^{\otimes n}$ is

$$
P_{e,n}(\rho, \sigma) = \frac{1}{2}\Bigl(1 - \bigl\|\pi_0 \rho^{\otimes n} - \pi_1 \sigma^{\otimes n}\bigr\|_1\Bigr).
$$

Define the *quantum Chernoff quantity* $Q_{\mathrm{QCB}}(\rho, \sigma) = \inf_{s \in (0, 1)} \operatorname{Tr}(\rho^s \sigma^{1-s}) \in [0, 1]$ and the *quantum Chernoff divergence* $\xi_{\mathrm{QCB}}(\rho, \sigma) = -\ln Q_{\mathrm{QCB}}(\rho, \sigma) \in [0, \infty]$.

(Nussbaum–Szkoła 2009, Theorem 2.1) Whenever $\rho$ and $\sigma$ are not orthogonal ($\operatorname{Tr}(\rho\sigma) > 0$, equivalently $Q_{\mathrm{QCB}}(\rho, \sigma) > 0$),

$$
\lim_{n \to \infty} -\frac{1}{n}\ln P_{e,n}(\rho, \sigma) = \xi_{\mathrm{QCB}}(\rho, \sigma) = -\ln \inf_{s \in (0, 1)} \operatorname{Tr}\bigl(\rho^s \sigma^{1-s}\bigr).
$$

When $\rho$ and $\sigma$ are orthogonal, $P_{e,n} = 0$ and $\xi_{\mathrm{QCB}} = +\infty$; when $\rho = \sigma$, $P_{e,n} = \min(\pi_0, \pi_1)$ and $\xi_{\mathrm{QCB}} = 0$.

## Proof sketch

Nussbaum and Szkoła map the eigenbases $\{(\lambda_i, |u_i\rangle)\}$ of $\rho$ and $\{(\mu_j, |v_j\rangle)\}$ of $\sigma$ to classical distributions $P(i, j) = \lambda_i |\langle u_i | v_j \rangle|^2$ and $Q(i, j) = \mu_j |\langle u_i | v_j \rangle|^2$ on $[d]^2$ sharing the exact Chernoff exponent $\xi_{\mathrm{QCB}}(\rho, \sigma)$, and relate $P_{e,n}$ to the classical testing error of $(P^{\otimes n}, Q^{\otimes n})$ via a projector lower bound.

## Depends on

- [Quantum Chernoff bound for symmetric state discrimination](quantum-chernoff-bound.md)
- [Holevo–Helstrom theorem](../../quantum-operations/holevohelstrom-theorem.md)

## Proof depends on

- [Quantum Chernoff bound for symmetric state discrimination](quantum-chernoff-bound.md)

## Sources

- M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum hypothesis testing*, Ann. Stat. 37 (2009), 1040–1057, Theorem 2.1. <https://doi.org/10.1214/08-AOS593>
