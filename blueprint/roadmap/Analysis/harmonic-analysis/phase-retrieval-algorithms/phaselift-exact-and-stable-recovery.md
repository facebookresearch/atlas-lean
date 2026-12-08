# Exact and noise-stable recovery by PhaseLift under Gaussian measurements

With $m \ge c_0 n$ independent Gaussian measurement vectors in $\mathbb{R}^n$ or $\mathbb{C}^n$, the PhaseLift semidefinite program succeeds with exponentially high probability simultaneously for all signals $x_0 \in \mathbb{K}^n$, achieving exact recovery in the noiseless case and optimal error scaling under additive measurement noise.

Let $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ and let $a_1, \dots, a_m \in \mathbb{K}^n$ be independent standard Gaussian vectors ($a_j \sim \mathcal{N}(0, I_n)$ for $\mathbb{K} = \mathbb{R}$, or $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ for $\mathbb{K} = \mathbb{C}$). There exist universal positive constants $c_0, c_1, \gamma, C_0 > 0$ such that whenever $m \ge c_0 n$, the following holds with probability at least $1 - c_1 e^{-\gamma m}$ simultaneously for every signal $x_0 \in \mathbb{K}^n$:

1. **Noiseless exact recovery.** Every solution $\widehat{X}$ to the PhaseLift SDP $\min \{\operatorname{tr}(X) : \mathcal{A}(X) = \mathcal{A}(x_0 x_0^*),\ X \succeq 0\}$ (and even the feasibility problem $\mathcal{A}(X) = \mathcal{A}(x_0 x_0^*)$, $X \succeq 0$ in Candès–Li) satisfies $\widehat{X} = x_0 x_0^*$.
2. **Noise-stable recovery.** Given noisy measurements $b = \mathcal{A}(x_0 x_0^*) + \eta$ with $\eta \in \mathbb{R}^m$, any minimizer $\widehat{X}$ of $\min_{X \succeq 0} \|\mathcal{A}(X) - b\|_1$ satisfies

$$
\|\widehat{X} - x_0 x_0^*\|_F \le C_0\,\frac{\|\eta\|_1}{m},
$$

and its leading rank-one approximation $\hat{x}$ satisfies $d_\sim(\hat{x}, x_0) \le C_0' \min\bigl(\|x_0\|_2, \frac{\|\eta\|_1}{m \|x_0\|_2}\bigr)$.

## Expansion

Decomposing this probabilistic recovery guarantee into elementary results requires: (i) proving the uniform $\ell_1 / \ell_2$ restricted-isometry / lower-bound property for Gaussian quadratic forms on rank-$\le 2$ Hermitian matrices via Mendelson's small-ball method or $\varepsilon$-net arguments with $m \ge c_0 n$; (ii) constructing the truncated Gaussian dual certificate $Y = m^{-1} \sum_j (|\langle a_j, u \rangle|^2 \mathbf{1}_{|\langle a_j, u \rangle| \le 3} - \beta) a_j a_j^*$ (where $u = x_0 / \|x_0\|_2$) and bounding $\|P_{T^\perp} Y\|_{\mathrm{op}}$ and $\|P_T(Y - I)\|_F$ via matrix Bernstein / sub-exponential concentration; and (iii) combining both with the deterministic dual-certificate optimality lemma and perturbation bounds for the leading eigenvector.

## Depends on

- [PhaseLift matrix lifting and semidefinite relaxation](phaselift-lifting-and-sdp-relaxation.md)
- [Dual-certificate optimality criterion for PhaseLift](phaselift-dual-certificate-optimality.md)

## Proof depends on

- [PhaseLift matrix lifting and semidefinite relaxation](phaselift-lifting-and-sdp-relaxation.md)
- [Dual-certificate optimality criterion for PhaseLift](phaselift-dual-certificate-optimality.md)

## Sources

- E. J. Candès, T. Strohmer, and V. Voroninski, *PhaseLift: Exact and stable signal recovery from magnitude measurements via convex programming*, Comm. Pure Appl. Math. 66 (2013), 1241–1274, Theorems 1.1 and 1.2, [doi:10.1002/cpa.21432](https://doi.org/10.1002/cpa.21432).
- E. J. Candès and X. Li, *Solving quadratic equations via PhaseLift when there are about as many equations as unknowns*, Found. Comput. Math. 14 (2014), 1017–1026, Theorems 1.1 and 1.2, [doi:10.1007/s10208-013-9162-z](https://doi.org/10.1007/s10208-013-9162-z).
