# Exact and noise-stable recovery by PhaseLift under Gaussian measurements

With $m \ge c_0 n$ independent Gaussian measurement vectors in $\mathbb{R}^n$ or $\mathbb{C}^n$, the PhaseLift semidefinite program succeeds with exponentially high probability simultaneously for all signals $x_0 \in \mathbb{K}^n$, achieving exact recovery in the noiseless case and optimal error scaling under additive measurement noise.

Let $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ and let $a_1, \dots, a_m \in \mathbb{K}^n$ be independent standard Gaussian vectors ($a_j \sim \mathcal{N}(0, I_n)$ for $\mathbb{K} = \mathbb{R}$, or $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ for $\mathbb{K} = \mathbb{C}$). There exist universal positive constants $c_0, c_1, \gamma, C_0 > 0$ such that whenever $m \ge c_0 n$, the following holds with probability at least $1 - c_1 e^{-\gamma m}$ simultaneously for every signal $x_0 \in \mathbb{K}^n$:

1. **Noiseless exact recovery.** Every solution $\widehat{X}$ to the PhaseLift SDP $\min \{\operatorname{tr}(X) : \mathcal{A}(X) = \mathcal{A}(x_0 x_0^*),\ X \succeq 0\}$ (and even the feasibility problem $\mathcal{A}(X) = \mathcal{A}(x_0 x_0^*)$, $X \succeq 0$ in Candès–Li) satisfies $\widehat{X} = x_0 x_0^*$.
2. **Noise-stable recovery.** Given noisy measurements $b = \mathcal{A}(x_0 x_0^*) + \eta$ with $\eta \in \mathbb{R}^m$, any minimizer $\widehat{X}$ of $\min_{X \succeq 0} \|\mathcal{A}(X) - b\|_1$ satisfies

$$
\|\widehat{X} - x_0 x_0^*\|_F \le C_0\,\frac{\|\eta\|_1}{m},
$$

and its leading rank-one approximation $\hat{x}$ satisfies $d_\sim(\hat{x}, x_0) \le C_0' \min\bigl(\|x_0\|_2, \frac{\|\eta\|_1}{m \|x_0\|_2}\bigr)$.

## Depends on

- [PhaseLift matrix lifting and semidefinite relaxation](phaselift-lifting-and-sdp-relaxation.md)
- [Dual-certificate optimality criterion for PhaseLift](phaselift-dual-certificate-optimality.md)

## Proof depends on


- [PhaseLift matrix lifting and semidefinite relaxation](phaselift-lifting-and-sdp-relaxation.md)
- [Dual-certificate optimality criterion for PhaseLift](phaselift-dual-certificate-optimality.md)
- [Trace comparison for positive semidefinite Gaussian measurements](phaselift-gaussian-trace-comparison.md)
- [Real Gaussian PhaseLift certificates simultaneously for all directions](phaselift-uniform-gaussian-certificates.md)
- [A deterministic PhaseLift matrix error bound from a dual certificate](phaselift-certificate-matrix-error-bound.md)

## Expansion

The real Gaussian trace comparison and the fixed-signal and simultaneous real certificates are accounted for. The deterministic matrix error lemma reduces recovery for nonzero real signals to these inputs and a uniform rank-two measurement lower bound. At zero residual it implies uniqueness among positive semidefinite matrices, hence also uniqueness for the trace-minimization program. For the noisy fit, comparison with the true lifted matrix and the triangle inequality give $\|\mathcal A(\widehat X-x_0x_0^\top)\|_1\le 2\|\eta\|_1$.

The remaining probabilistic steps are the uniform rank-two lower bounds in both fields and the complex Gaussian positive semidefinite upper bound. The complex argument also needs fixed-signal and simultaneous certificates with constants that suffice for the complex measurement estimates, and a corresponding deterministic argument for noiseless feasibility uniqueness and noisy matrix stability. The indistinguishability lower bound for optimal noise scaling is not covered by these pages. The zero signal must be treated separately from any estimate that divides by $\|x_0\|_2$.

The vector estimate requires both a perturbation argument and a correction to its large-noise branch. The trace cap used in Candès–Strohmer–Voroninski, Section 6, does not hold for the unconstrained residual minimizer. In dimension one, take $x_0=1$ and data $b_i=R^2|a_i|^2$ with $R>1$. If at least one $a_i$ is nonzero, the unique positive semidefinite residual minimizer is $R^2$. Its leading factor has phase-aligned error $R-1$, whereas the claimed minimum is bounded by $\|x_0\|_2=1$. Thus the stated saturation bound does not hold for that estimator under arbitrary additive noise.

## Sources


- E. J. Candès, T. Strohmer, and V. Voroninski, *PhaseLift: Exact and stable signal recovery from magnitude measurements via convex programming*, Comm. Pure Appl. Math. 66 (2013), 1241–1274, Theorems 1.1 and 1.2, [doi:10.1002/cpa.21432](https://doi.org/10.1002/cpa.21432).
- E. J. Candès and X. Li, *Solving quadratic equations via PhaseLift when there are about as many equations as unknowns*, Found. Comput. Math. 14 (2014), 1017–1026, Theorems 1.1 and 1.2, [doi:10.1007/s10208-013-9162-z](https://doi.org/10.1007/s10208-013-9162-z).
- E. J. Candès and X. Li, "Solving quadratic equations via PhaseLift when there are about as many equations as unknowns", Found. Comput. Math. 14 (2014), 1017–1026, doi:10.1007/s10208-013-9162-z; arXiv:1208.6247v2, Theorem 1.3 and Section 2.3.

