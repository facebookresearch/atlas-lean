# Local versus global cost-function barren plateaus in shallow circuits

In a shallow alternating layered ansatz of $m$-qubit local $2$-design blocks of depth $L$ on $n$ qubits, global cost functions (such as $I - |0^n\rangle\langle 0^n|$) suffer exponential barren plateaus already at depth $L = O(1)$, whereas local cost functions with $\Omega(1/\operatorname{poly}(n))$ local state-observable purity retain $\Omega(1/\operatorname{poly}(n))$ gradient variance for depths $L = O(\log n)$.

Consider an $n$-qubit *alternating layered ansatz* $U(\boldsymbol{\theta})$ of depth $L \ge 1$ built from alternating brick-wall layers of independent $m$-qubit blocks ($m \ge 2$ fixed, dividing $n$) where each block is drawn from a local unitary $2$-design on $U(2^m)$. Compare a *global cost* $O_G = c_0 I + c_1 \bigotimes_{k=1}^{n/m} O_k$ (such as $I - |0^n\rangle\langle 0^n|$) against a *local cost* $O_L = c_0 I + \sum_{i=1}^{S} c_i \hat{O}_i$ where each $\hat{O}_i$ acts nontrivially on at most $m$ qubits within a single block. For any density operator $\rho_B = \operatorname{Tr}_{\bar{B}}(\rho_0)$ reduced onto an $m$-qubit block $B$, write $D_{\mathrm{HS}}(\rho_B, I_B / 2^m) = \operatorname{Tr}(\rho_B^2) - 2^{-m}$ for its squared Hilbert–Schmidt distance to the maximally mixed state $I_B / 2^m$, and similarly $D_{\mathrm{HS}}(\hat{O}_i, \operatorname{Tr}(\hat{O}_i) I_B / 2^m) = \operatorname{Tr}(\hat{O}_i^2) - 2^{-m}(\operatorname{Tr} \hat{O}_i)^2$ for an $m$-qubit local observable $\hat{O}_i$.

**(1) Global cost barren plateau at shallow depth.** (Cerezo–Sone–Volkoff–Cincio–Coles 2021, Theorem 1) For a global observable $O_G = c_0 I + c_1 \bigotimes_{k=1}^{n/m} O_k$ with $\operatorname{Tr}(O_k^2) \le 2^m$ and initial state $\rho_0 = |0^n\rangle\langle 0^n|$, the variance of $\partial_{\theta_\nu} C_G(\boldsymbol{\theta})$ satisfies

$$
\operatorname{Var}_{\boldsymbol{\theta}}\!\left[\frac{\partial C_G(\boldsymbol{\theta})}{\partial \theta_\nu}\right] \le F_n(L) = O\!\left(2^{-\Omega(n)}\right)
$$

for every depth $L \in O(\operatorname{poly}(\log n))$ (at depth $L = 1$, each independent $m$-qubit block contributes a contraction factor proportional to $2^m / (2^m + 1)$ or $(2^m + 1)^{-1}$ depending on the observable's trace structure, producing exponential decay in $n/m$).

**(2) Local cost trainability up to logarithmic depth.** (Cerezo–Sone–Volkoff–Cincio–Coles 2021, Theorem 2) Suppose $\theta_\nu$ lies in the backward light cone of a local term $c_i \hat{O}_i$ whose coefficient and local Hilbert–Schmidt distances satisfy $c_i^2\,\varepsilon(\rho_0)\,\varepsilon(\hat{O}_i) = \Omega(1/\operatorname{poly}(n))$, where $\varepsilon(\rho_0)$ is the minimum over all $m$-qubit blocks $B$ in the backward light cone of $D_{\mathrm{HS}}(\operatorname{Tr}_{\bar{B}}(\rho_0), I_B / 2^m) = \operatorname{Tr}(\rho_B^2) - 2^{-m}$ and $\varepsilon(\hat{O}_i) = D_{\mathrm{HS}}(\hat{O}_i, \operatorname{Tr}(\hat{O}_i) I_B / 2^m)$. Then

$$
\operatorname{Var}_{\boldsymbol{\theta}}\!\left[\frac{\partial C_L(\boldsymbol{\theta})}{\partial \theta_\nu}\right] \ge G_n(L) = \Omega\!\left(\frac{1}{\operatorname{poly}(n)}\right) \qquad \text{whenever } L = O(\log n).
$$

## Proof sketch

Evaluate the second moment layer by layer using the local $2$-design Weingarten formula on each $m$-qubit block. Each block projects an input operator onto the span of the block identity and the traceless block subspace, contracting the traceless weight by a constant factor $2^m / (2^m + 1)$ (or smaller) per block. For the global projector $|0^n\rangle\langle 0^n| = \bigotimes_{k=1}^{n/m} |0^m\rangle\langle 0^m|$, all $n/m$ blocks contract simultaneously at depth $L = 1$, producing exponential suppression $2^{-\Omega(n)}$. For a local $m$-qubit observable, the backward light cone at depth $L$ contains at most $O(L)$ blocks, so the survival factor decays only as $(2^m/(2^m+1))^{O(L)} = 1/\operatorname{poly}(n)$ when $L = O(\log n)$, which multiplied by the $\Omega(1/\operatorname{poly}(n))$ prefactor $c_i^2\,\varepsilon(\rho_0)\,\varepsilon(\hat{O}_i)$ remains inverse-polynomial in $n$.

## Depends on

- [Barren-plateau exponential gradient concentration on unitary 2-design circuits](barren-plateau-variance-concentration-for-2-design-circuits.md)

## Proof depends on

- [Unitary t-designs and the 2-design Weingarten integration formula](unitary-t-designs-and-weingarten-integration.md)
- [Barren-plateau exponential gradient concentration on unitary 2-design circuits](barren-plateau-variance-concentration-for-2-design-circuits.md)

## Sources

- M. Cerezo, A. Sone, T. Volkoff, L. Cincio and P. J. Coles, *Cost function dependent barren plateaus in shallow parametrized quantum circuits*, Nature Commun. 12 (2021), 1791, Theorems 1 and 2. <https://doi.org/10.1038/s41467-021-21728-w>
