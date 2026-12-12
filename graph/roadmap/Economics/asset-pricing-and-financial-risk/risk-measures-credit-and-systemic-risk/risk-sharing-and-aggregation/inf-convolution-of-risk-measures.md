# Inf-convolution of risk measures

Let $\mathcal{X}$ be the space of bounded measurable functions on a measurable space $(\Omega, \mathcal{F})$ and let $\mathcal{M}_{1,f}$ be the set of finitely additive probabilities on $\mathcal{F}$. The *penalty* of a [convex risk measure](../monetary-risk-measures/monetary-and-convex-risk-measures.md) $\rho$ on $\mathcal{X}$ is $\alpha(Q) = \sup_{\Psi \in \mathcal{X}} (E_Q[-\Psi] - \rho(\Psi))$ for $Q \in \mathcal{M}_{1,f}$. The *inf-convolution* of two convex risk measures is

$$
\rho_1 \,\square\, \rho_2 (\Psi) = \inf_{H \in \mathcal{X}} \big( \rho_1(\Psi - H) + \rho_2(H) \big),
$$

the least total risk when the position $\Psi$ is split into the parts $\Psi - H$ and $H$ borne by two agents. For $\gamma > 0$ the *dilated* risk measure is $\rho_\gamma(\Psi) = \gamma \rho(\Psi/\gamma)$, with penalty $\gamma\alpha$.

**Theorem.**

1. Let $\rho_1, \rho_2$ be convex risk measures with penalties $\alpha_1, \alpha_2$, and assume $\rho_1 \square \rho_2(0) > -\infty$. Then $\rho_1 \square \rho_2$ is a convex risk measure, finite on $\mathcal{X}$, with penalty $\alpha_1 + \alpha_2$. If $\rho_1$ is continuous from below, so is $\rho_1 \square \rho_2$. The acceptance set of $\rho_1 \square \rho_2$ contains the sum of the acceptance sets of $\rho_1$ and $\rho_2$, since $\rho_1 \square \rho_2(\Psi_1 + \Psi_2)$ $\le \rho_1(\Psi_1) + \rho_2(\Psi_2)$.
2. For a convex set $\mathcal{H} \subseteq \mathcal{X}$ of hedging positions with $\inf\{ \rho(-H) : H \in \mathcal{H} \} > -\infty$, the residual risk $\rho_{\mathcal{H}}(\Psi)$ $= \inf\{ \rho(\Psi - H) : H \in \mathcal{H} \}$ is a convex risk measure with penalty $\alpha(Q) + \sup_{H \in \mathcal{H}} E_Q[-H]$; if $\mathcal{H}$ is a cone, its penalty is $\alpha(Q)$ on $\{ Q : E_Q[H] \ge 0 \text{ for all } H \in \mathcal{H} \}$ and $\infty$ elsewhere.
3. For dilations of one convex risk measure $\rho$ and $\gamma, \gamma' > 0$: $\rho_\gamma \square \rho_{\gamma'} = \rho_{\gamma + \gamma'}$, and the split $F^* = \frac{\gamma'}{\gamma + \gamma'} X$ attains the infimum, $\rho_{\gamma + \gamma'}(X)$ $= \rho_\gamma(X - F^*) + \rho_{\gamma'}(F^*)$. Moreover, $\rho$ is coherent if and only if $\rho_\gamma = \rho$ for all $\gamma > 0$.

## Depends on

- [Monetary and convex risk measures](../monetary-risk-measures/monetary-and-convex-risk-measures.md): convex risk measures.

## Proof depends on

- Parts 1–3 are verified from the axioms and the definition of the penalty $\alpha(Q) = \sup_\Psi (E_Q[-\Psi] - \rho(\Psi))$ by the conjugate algebra of the source (proof of Theorem 3.6 and of Theorem 3.9); no representation theorem is used.

## Sources

- P. Barrieu and N. El Karoui, “Inf-convolution of risk measures and optimal risk transfer”, *Finance and Stochastics* 9(2) (2005), 269–298, <https://doi.org/10.1007/s00780-005-0152-0>; refereed accepted manuscript in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/2829/1/Info_convolution_of_risk_measures%28lsero%29.pdf>: Section 3.1 (Definition 3.5) and Section 3.2 (Theorem 3.6 with its proof, Corollary 3.7, Definition 3.8, Theorem 3.9 and Proposition 3.10 (i) with their proofs).
