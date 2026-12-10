# Forward box invariance and global well-posedness of coupled Wilson–Cowan networks

For globally Lipschitz sigmoidal firing-rate functions taking values in $[0, 1]$, the coupled $N$-region Wilson–Cowan connectome ODE leaves a compact hypercube positively invariant and admits a unique global solution for all $t \ge 0$.

**Theorem.** In the $N$-node coupled Wilson–Cowan connectome model with $\tau_E, \tau_I > 0$, $r_E, r_I \ge 0$, and globally Lipschitz functions $S_E, S_I : \mathbb{R} \to [0, 1]$, define the compact hypercube

$$
\mathcal{B} = \left[0,\, \frac{1}{1 + r_E}\right]^N \times \left[0,\, \frac{1}{1 + r_I}\right]^N \subseteq [0, 1]^{2N}.
$$

1. At every boundary point of $\mathcal{B}$, the vector field points inward or tangentially: for each $k$, $\dot{E}_k \ge 0$ when $E_k = 0$ and $\dot{E}_k \le 0$ when $E_k = (1 + r_E)^{-1}$ (and symmetrically for $I_k$ at $0$ and $(1 + r_I)^{-1}$).
2. Consequently, $\mathcal{B}$ is forward invariant, and for every initial state $(E(0), I(0)) \in \mathcal{B}$ there exists a unique continuously differentiable global solution $(E(t), I(t)) \in \mathcal{B}$ defined for all $t \in [0, \infty)$.

**Derivation.** Since $S_E \in [0, 1]$, when $E_k = 0$ we have $\tau_E \dot{E}_k = S_E(\cdot) \ge 0$; when $E_k = (1 + r_E)^{-1}$, $1 - r_E E_k = (1 + r_E)^{-1} > 0$, so $\tau_E \dot{E}_k = (1 + r_E)^{-1}(S_E(\cdot) - 1) \le 0$. The same inequalities hold for $I_k$. On the compact box $\mathcal{B}$, the vector field is Lipschitz continuous (as a product of bounded affine and Lipschitz functions), so Picard–Lindelöf local existence combined with Nagumo forward invariance yields global existence and uniqueness on $[0, \infty)$.

## Depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md)

## Proof depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md)

## Sources

- H. R. Wilson and J. D. Cowan, "Excitatory and inhibitory interactions in localized populations of model neurons," *Biophysical Journal* 12(1) (1972), 1–24. <https://doi.org/10.1016/S0006-3495(72)86068-5>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 11. <https://doi.org/10.1007/978-0-387-87708-2>
