# Stationary distribution of a rank-one perturbed gene network chain

**Theorem (rank-one perturbation).** Let $P$ be an irreducible row-stochastic matrix on a finite nonempty state space $S$, $e$ the all-ones vector, and $\pi$ a stationary distribution of $P$ ($\pi \ge 0$, $\pi^{\mathsf T}e = 1$, $\pi^{\mathsf T}P = \pi^{\mathsf T}$). Let $a, b \in \mathbb R^S$ with $b^{\mathsf T}e = 0$ be such that $\tilde P = P + ab^{\mathsf T}$ is also irreducible and row-stochastic, let $\tilde\pi$ be a stationary distribution of $\tilde P$, and put $Z = (I - P + e\pi^{\mathsf T})^{-1}$ and $d = 1 - b^{\mathsf T}Za$. Then $\pi$ is the only vector $\mu$ with $\mu^{\mathsf T}e = 1$ and $\mu^{\mathsf T}P = \mu^{\mathsf T}$, and $\tilde\pi$ is the only such vector for $\tilde P$; the matrices $I - P + e\pi^{\mathsf T}$ and $I - \tilde P + e\tilde\pi^{\mathsf T}$ are nonsingular; $d \ne 0$; and

$$\tilde\pi^{\mathsf T} = \pi^{\mathsf T} + \frac{\pi^{\mathsf T}a}{d}\;b^{\mathsf T}Z,$$

$$\tilde Z = (I - \tilde P + e\tilde\pi^{\mathsf T})^{-1} = \Big[I - \frac{(\pi^{\mathsf T}a)\,e\,b^{\mathsf T}Z}{d}\Big]\Big[Z + \frac{Zab^{\mathsf T}Z}{d}\Big].$$

**Gene flipping at one state.** On Boolean states $\{0,1\}^n$, control that flips gene $g$ in state $x$ replaces row $p_x$ of $P$ by the row $p_{\tilde x}$ of the flipped state $\tilde x$. This is the case $a = e_x$, $b = p_{\tilde x} - p_x$ of the theorem, when the controlled chain is irreducible; there $\pi^{\mathsf T}a = \pi_x$ and $Za = z_x$, the column of $Z$ indexed by $x$, so

$$\tilde\pi^{\mathsf T} = \pi^{\mathsf T} + \frac{\pi_x}{1 - (p_{\tilde x} - p_x)^{\mathsf T}z_x}\,(p_{\tilde x} - p_x)^{\mathsf T}Z.$$

## Expansion

For the perturbation theorem, write $\tilde\pi^{\mathsf T}(I - \tilde P) = 0$ as $\tilde\pi^{\mathsf T}(I - P) = (\tilde\pi^{\mathsf T}a)\,b^{\mathsf T}$; multiplying by $Z$ and using $(I-P)Z = I - e\pi^{\mathsf T}$, $b^{\mathsf T}e = 0$ and $\tilde\pi^{\mathsf T}e = 1$ gives $\tilde\pi^{\mathsf T} = \pi^{\mathsf T} + (\tilde\pi^{\mathsf T}a)\,b^{\mathsf T}Z$; solving for the scalar $\tilde\pi^{\mathsf T}a$ yields the formula.

Proof prerequisites:

- [Existence of a stationary distribution](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)
- [Uniqueness of the stationary distribution of a primitive chain](../../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/stationary-unique.md)

## Sources

- X. Qian, I. Ivanov, N. Ghaffari, E. R. Dougherty, "Intervention in gene regulatory networks via greedy control policies based on long-run behavior", BMC Systems Biology 3 (2009) 61, Theorems 1–3 and the gene-flipping specialization, <https://doi.org/10.1186/1752-0509-3-61>, PMCID PMC2728102.
