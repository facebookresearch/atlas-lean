# Gibbs variational principle for density operators

On a finite-dimensional quantum system the Gibbs state $e^{-\beta H}/Z$ uniquely minimizes $\beta \operatorname{tr}(\rho H) - S(\rho)$ over density operators, the gap being a relative entropy. Hence it minimizes the free energy at positive temperature and maximizes the von Neumann entropy among states of the same mean energy.

Let $n \ge 1$, $H$ a Hermitian $n \times n$ complex matrix and $\beta \in \mathbb{R}$. Put $Z(\beta) = \operatorname{tr} e^{-\beta H} > 0$ and $\rho_\beta = e^{-\beta H}/Z(\beta)$, a positive definite [density matrix](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md). Write $S(\rho) = -\operatorname{tr}(\rho \ln \rho)$ for the [von Neumann entropy](../../../QuantumInformation/quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md) in nats (with $0 \ln 0 = 0$; it is $\ln 2$ times the entropy in bits) and $D(\rho \| \sigma)$ for the [Umegaki relative entropy](../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-relative-entropy/umegaki-relative-entropy.md) in nats.

1. For every density matrix $\rho$,

    $$
    \beta \operatorname{tr}(\rho H) - S(\rho) + \ln Z(\beta) = D(\rho \,\|\, \rho_\beta) \ge 0 ,
    $$

    with equality exactly when $\rho = \rho_\beta$.

2. If $\beta > 0$, the free energy $F_\beta(\rho) = \operatorname{tr}(\rho H) - \beta^{-1} S(\rho)$ satisfies $F_\beta(\rho) \ge -\beta^{-1} \ln Z(\beta)$, with equality exactly at $\rho = \rho_\beta$.

3. Suppose $H$ is not a multiple of the identity, with smallest and largest eigenvalues $\lambda_{\min} < \lambda_{\max}$, and let $\lambda_{\min} < E < \lambda_{\max}$. There is exactly one $\beta \in \mathbb{R}$ with $\operatorname{tr}(\rho_\beta H) = E$, and $\rho_\beta$ is the unique maximizer of $S$ over density matrices with $\operatorname{tr}(\rho H) = E$. This $\beta$ is positive, zero or negative according as $E$ is below, equal to or above $\operatorname{tr}(H)/n$.

At $E = \lambda_{\min}$ every state of that energy is supported on the ground eigenspace, and the entropy maximizer is the normalized projection onto it, which is no Gibbs state; similarly at $\lambda_{\max}$. Negative $\beta$ is meaningful here because the spectrum is bounded.

## Depends on

- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Von Neumann entropy and Holevo information](../../../QuantumInformation/quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Support inclusion and Umegaki relative entropy](../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-relative-entropy/umegaki-relative-entropy.md)

## Proof depends on

- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Von Neumann entropy and Holevo information](../../../QuantumInformation/quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Support inclusion and Umegaki relative entropy](../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-relative-entropy/umegaki-relative-entropy.md)
- [Nonnegativity of quantum relative entropy for singular states (Klein's inequality)](../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-nonnegativity.md)
- [Quantum Pinsker inequality in nats](../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-relative-entropy/quantum-pinsker-inequality.md)

## Expansion

Since $\rho_\beta$ is positive definite, the support condition holds for every $\rho$, and $\ln \rho_\beta = -\beta H - \ln Z(\beta) \, I$. Hence $D(\rho \| \rho_\beta) = \operatorname{tr}(\rho \ln \rho) + \beta \operatorname{tr}(\rho H) + \ln Z(\beta)$, which is the identity of part 1; nonnegativity is Klein's inequality and the equality case follows from the quantum Pinsker inequality, $D(\rho\|\sigma) \ge \tfrac12 \|\rho - \sigma\|_1^2$. Part 2 divides part 1 by $\beta > 0$. For part 3, $U(\beta) = \operatorname{tr}(\rho_\beta H)$ is smooth with $U'(\beta) = -\big(\operatorname{tr}(\rho_\beta H^2) - U(\beta)^2\big)$, a variance in the faithful state $\rho_\beta$, strictly negative because $H$ is not scalar; $U(0) = \operatorname{tr}(H)/n$, $U \to \lambda_{\min}$ as $\beta \to +\infty$ and $U \to \lambda_{\max}$ as $\beta \to -\infty$ (diagonalize $H$). So $U$ is a decreasing bijection onto $(\lambda_{\min}, \lambda_{\max})$, and on the constraint set part 1 reads $S(\rho) = \beta E + \ln Z(\beta) - D(\rho \| \rho_\beta) \le S(\rho_\beta)$, with equality only at $\rho_\beta$.

## Sources

- J. von Neumann, "Thermodynamik quantenmechanischer Gesamtheiten", *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* 1927, 273–291 (no DOI). [EuDML](https://eudml.org/doc/59231)
- O. Klein, "Zur quantenmechanischen Begründung des zweiten Hauptsatzes der Wärmelehre", *Zeitschrift für Physik* 72 (1931), 767–775. [doi:10.1007/BF01341997](https://doi.org/10.1007/BF01341997)
- A. Wehrl, "General properties of entropy", *Reviews of Modern Physics* 50 (1978), 221–260. [doi:10.1103/RevModPhys.50.221](https://doi.org/10.1103/RevModPhys.50.221)
