# Quantum Chernoff bound for symmetric state discrimination

For $n$ copies of $\rho$ and $\sigma$ with priors $\pi_0, \pi_1$, the minimum symmetric error probability is at most $\inf_{s \in (0,1)} \pi_0^s \pi_1^{1-s}(\operatorname{Tr}\rho^s\sigma^{1-s})^n$.

Let $\rho$ and $\sigma$ be density operators on a positive finite-dimensional complex Hilbert space $\mathcal{H}$, and let $\pi_0, \pi_1 > 0$ ($\pi_0 + \pi_1 = 1$) be fixed prior probabilities. By the Holevo–Helstrom theorem, the minimum symmetric error probability for distinguishing $\rho^{\otimes n}$ from $\sigma^{\otimes n}$ over all two-outcome POVMs on $\mathcal{H}^{\otimes n}$ is

$$
P_{e,n}(\rho, \sigma) = \frac{1}{2}\Bigl(1 - \bigl\|\pi_0 \rho^{\otimes n} - \pi_1 \sigma^{\otimes n}\bigr\|_1\Bigr).
$$

Define the *quantum Chernoff quantity* $Q_{\mathrm{QCB}}(\rho, \sigma) = \inf_{s \in (0, 1)} \operatorname{Tr}(\rho^s \sigma^{1-s}) \in [0, 1]$ and the *quantum Chernoff divergence* $\xi_{\mathrm{QCB}}(\rho, \sigma) = -\ln Q_{\mathrm{QCB}}(\rho, \sigma) \in [0, \infty]$.

(Audenaert et al. 2007, Theorem 1) For all positive semidefinite operators $A, B$ and every $s \in (0, 1)$, $\frac{1}{2}\operatorname{Tr}(A + B - |A - B|) \le \operatorname{Tr}(A^s B^{1-s})$. Setting $A = \pi_0 \rho^{\otimes n}$ and $B = \pi_1 \sigma^{\otimes n}$ yields for every integer $n \ge 1$,

$$
P_{e,n}(\rho, \sigma) \le \inf_{s \in (0, 1)} \pi_0^s \pi_1^{1-s} \bigl(\operatorname{Tr}(\rho^s \sigma^{1-s})\bigr)^n.
$$

## Proof sketch

Audenaert et al. prove the trace inequality $\operatorname{Tr}(A + B - |A - B|) \le 2\operatorname{Tr}(A^s B^{1-s})$ ($s \in [0, 1]$) by writing $P_+$ for the projector onto the nonnegative eigenspace of $A - B$ (so $\frac{1}{2}\operatorname{Tr}(A + B - |A - B|) = \operatorname{Tr}(A(I - P_+)) + \operatorname{Tr}(B P_+)$), reducing via continuity and perturbation to $A, B > 0$, and using the operator-monotonicity / integral representation of $x \mapsto x^s$ to show $\operatorname{Tr}(A^s B^{1-s}) \ge \operatorname{Tr}(A(I - P_+)) + \operatorname{Tr}(B P_+)$.

## Depends on

- [Holevo–Helstrom theorem](../../quantum-operations/holevohelstrom-theorem.md)
- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Holevo–Helstrom theorem](../../quantum-operations/holevohelstrom-theorem.md)
- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Sources

- K. M. R. Audenaert, J. Calsamiglia, R. Muñoz-Tapia, E. Bagan, Ll. Masanes, A. Acin and F. Verstraete, *Discriminating states: the quantum Chernoff bound*, Phys. Rev. Lett. 98 (2007), 160501, Theorem 1. <https://doi.org/10.1103/PhysRevLett.98.160501>
