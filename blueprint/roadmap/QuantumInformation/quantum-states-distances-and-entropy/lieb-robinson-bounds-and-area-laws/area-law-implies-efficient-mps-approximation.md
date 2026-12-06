# Rényi area law implies efficient matrix product state approximation

If an $N$-site pure state $|\psi\rangle \in (\mathbb{C}^d)^{\otimes N}$ satisfies a Rényi entanglement area law $S_\alpha(\rho_k) \le S_{\max}$ for some $\alpha \in (0, 1)$ across every contiguous cut $k = 1, \dots, N - 1$, then $|\psi\rangle$ is approximated in Euclidean norm within $\varepsilon \in (0, 1)$ by an MPS of bond dimension $D = \operatorname{poly}(N / \varepsilon) \cdot e^{O(S_{\max})}$.

Let $|\psi\rangle \in (\mathbb{C}^d)^{\otimes N}$ ($N \ge 2, d \ge 2$) be a unit vector. For each cut $k \in \{1, \dots, N-1\}$, let $\lambda_1^{(k)} \ge \lambda_2^{(k)} \ge \cdots \ge 0$ be the eigenvalues of the reduced state $\rho_k = \operatorname{Tr}_{\{k+1,\dots,N\}}|\psi\rangle\langle\psi|$, and for $\alpha \in (0, 1)$ define the *Rényi entanglement entropy* (in nats)

$$
S_\alpha(\rho_k) = \frac{1}{1 - \alpha} \ln \sum_j \bigl(\lambda_j^{(k)}\bigr)^\alpha.
$$

(Verstraete–Cirac 2006, Lemmas 1 and 2)

**(1) Single-cut Schmidt truncation tail bound.** For every integer bond dimension $D \ge 1$ and every $\alpha \in (0, 1)$, the discarded Schmidt weight $\varepsilon_k(D) = \sum_{j > D} \lambda_j^{(k)}$ obeys

$$
\varepsilon_k(D) \le \exp\!\left(\frac{1 - \alpha}{\alpha}\bigl(S_\alpha(\rho_k) - \ln D\bigr)\right).
$$

**(2) Global MPS approximation error.** Truncating all $N - 1$ bonds sequentially to bond dimension $D$ produces an MPS $|\psi_D\rangle$ satisfying $\||\psi\rangle - |\psi_D\rangle\|_2^2 \le 2 \sum_{k=1}^{N-1} \varepsilon_k(D)$. Consequently, if $S_\alpha(\rho_k) \le S_{\max}$ for all cuts $k$, choosing

$$
D = \left\lceil \left(\frac{2(N - 1)}{\varepsilon^2}\right)^{\frac{\alpha}{1 - \alpha}} e^{S_{\max}} \right\rceil = \operatorname{poly}\!\left(\frac{N}{\varepsilon}\right)\, e^{S_{\max}}
$$

guarantees $\||\psi\rangle - |\psi_D\rangle\|_2 \le \varepsilon$. Conversely, a von Neumann ($\alpha = 1$) area law alone does not guarantee polynomial-bond-dimension MPS approximability without a Rényi ($\alpha < 1$) bound (Schuch–Wolf–Verstraete–Cirac 2008).

## Proof sketch

Let $p_j = \lambda_j^{(k)}$ sorted nonincreasingly, and fix $D \ge 1$ and $\alpha \in (0, 1)$. Because $p_D \ge p_j$ for all $j > D$ and $D p_D^\alpha \le \sum_{j=1}^D p_j^\alpha \le \sum_j p_j^\alpha = e^{(1-\alpha) S_\alpha}$, we have $p_D \le (e^{(1-\alpha)S_\alpha}/D)^{1/\alpha}$. Therefore $\sum_{j > D} p_j = \sum_{j > D} p_j^{1-\alpha} p_j^\alpha \le p_D^{1-\alpha} \sum_j p_j^\alpha \le \bigl(e^{(1-\alpha)S_\alpha}/D\bigr)^{(1-\alpha)/\alpha} e^{(1-\alpha)S_\alpha} = \exp\bigl(\frac{1-\alpha}{\alpha}(S_\alpha - \ln D)\bigr)$. Summing the per-cut truncation errors over the $N - 1$ sequential canonical-form SVD projections gives $\||\psi\rangle - |\psi_D\rangle\|_2^2 \le 2 \sum_{k=1}^{N-1} \varepsilon_k(D)$, from which solving $2(N-1)\exp(\frac{1-\alpha}{\alpha}(S_{\max} - \ln D)) \le \varepsilon^2$ gives the stated bond dimension $D$.

## Depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Canonical form and Schmidt spectrum of matrix product states](../matrix-product-states-and-parent-hamiltonians/canonical-form-and-schmidt-spectrum-of-mps.md)

## Proof depends on

- [Canonical form and Schmidt spectrum of matrix product states](../matrix-product-states-and-parent-hamiltonians/canonical-form-and-schmidt-spectrum-of-mps.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Sources

- F. Verstraete and J. I. Cirac, *Matrix product states represent ground states faithfully*, Phys. Rev. B 73 (2006), 094423, Lemmas 1 and 2. <https://doi.org/10.1103/PhysRevB.73.094423>
- N. Schuch, M. M. Wolf, F. Verstraete and J. I. Cirac, *Entropy scaling and simulability by matrix product states*, Phys. Rev. Lett. 100 (2008), 030504, equations (1)–(6). <https://doi.org/10.1103/PhysRevLett.100.030504>
