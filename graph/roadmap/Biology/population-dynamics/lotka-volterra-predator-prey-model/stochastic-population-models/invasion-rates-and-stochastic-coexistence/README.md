# Invasion rates and stochastic coexistence

- [Invasion-rate criterion for stochastic coexistence](invasion-rate-criterion-for-stochastic-coexistence.md)
- [Two competitors in two switching environments](two-competitors-in-two-switching-environments.md)

## Boundary repulsion and irreducibility

The invasion rate $\lambda_i(\mu)$ of a missing species $i$ at a boundary
invariant law $\mu$ is the per-capita log growth rate of species $i$ at the
boundary, $f_i-\sigma_{ii}g_i^2/2$ (the correction term is present only when
there is environmental noise), integrated against $\mu$. It is the mean log
drift of species $i$ when it is rare and the resident species and the
environment are distributed according to $\mu$. For multiplicative ecological
diffusions under the hypotheses of Benaïm's Theorem 5.1, which include growth controls
besides the weighted condition, the argument uses positive weights $p_i$ and a
Lyapunov function equal to $\sum_i p_i\log(1/x_i)$ where that sum exceeds 1:
if the weighted rate $\sum_i p_i\lambda_i(\mu)$ is positive for every ergodic
boundary law $\mu$, the process is persistent, with no nondegeneracy
assumption on the noise.

Boundary repulsion alone gives neither a unique invariant law on the interior
nor convergence to it. The cited results obtain these from separate,
sufficient irreducibility hypotheses: a nondegenerate diffusion matrix when
there is no switching; in Hening and Li's piecewise deterministic setting, a
point accessible from every interior starting state that satisfies the strong
bracket condition; for switching diffusions, irreducibility and nondegeneracy
conditions; and in Benaïm's framework, an accessible Doeblin point. Here a
point is accessible from a state when, for each neighbourhood of the point,
the process started there enters that neighbourhood with positive probability
at some time. On the criterion page, item 1 is the repulsion conclusion; item
2 uses an accessible Doeblin point or a nondegenerate one-mode diffusion, and
item 3 gives an exponential bound in the latter case.

## Sources

- Alexandru Hening and Yao Li, *Stationary distributions of persistent ecological systems*, arXiv:2003.04398v2 (2021), <https://arxiv.org/abs/2003.04398v2>: the invasion rate (2.3) and the interpretation after it, as the averaged log growth rate of a species introduced at low density into the subcommunity described by $\mu$, and repulsion from the boundary in the interpretation after Theorem 2.1 (p. 6); nondegeneracy in Assumption A.1(1), the weakly accessible point and strong bracket condition for piecewise deterministic processes in Appendix A.2, and the irreducibility and nondegeneracy ingredient for switching diffusions in Appendix A.3, item (2) (pp. 42–44).
- Michel Benaïm, *Stochastic Persistence*, arXiv:1806.08450v3 (2023), <https://arxiv.org/abs/1806.08450v3>: Theorem 5.1 (hypotheses from Proposition 3.2 and (31)–(32), weighted condition (33)) and the logarithmic Lyapunov function in the proof of its part (ii) for $\alpha_i=1$, with the remark before the theorem that no nondegeneracy is assumed (pp. 32–33); accessibility (§4.3, p. 24) and the Doeblin condition (§4.4, (27)) used for uniqueness and convergence in Theorem 4.10.
