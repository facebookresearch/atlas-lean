# Local linear convergence of alternating projections for Gaussian phase retrieval

For $m \ge C n$ independent complex Gaussian measurement vectors in $\mathbb{C}^n$, the classical Gerchberg–Saxton alternating-projections map is with high probability a uniform contraction in the quotient metric on a constant-radius neighborhood of every target signal $x_0$, guaranteeing local linear convergence without resampling.

Let $a_1, \dots, a_m \in \mathbb{C}^n$ be independent complex standard Gaussian measurement vectors $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ with analysis operator $(C x)_j = \langle x, a_j \rangle$, and for any $x_0 \in \mathbb{C}^n \setminus \{0\}$ with $b = |C x_0|$ let $T_{x_0}(x) = (C^* C)^{-1} C^* P_M(C x)$ denote one Gerchberg–Saxton alternating-projections step.

There exist universal positive constants $C, c_1, \gamma, \varepsilon > 0$ and a contraction factor $\rho \in (0, 1)$ such that whenever $m \ge C n$, with probability at least $1 - c_1 e^{-\gamma m}$, simultaneously for **every** target signal $x_0 \in \mathbb{C}^n \setminus \{0\}$ and every iterate $x \in \mathbb{C}^n$ satisfying $d_{\sim}(x, x_0) \le \varepsilon \|x_0\|_2$,

$$
d_{\sim}\bigl(T_{x_0}(x),\, x_0\bigr) \le \rho\,d_{\sim}(x, x_0).
$$

Consequently, any initialization inside the local basin $d_\sim(z_0, x_0) \le \varepsilon \|x_0\|_2$ (for instance provided by spectral initialization when $m \ge c_0 n \log n$, or in the resampled alternating-minimization setting of Netrapalli–Jain–Sanghavi) converges geometrically to $x_0$ up to global phase.

## Expansion

Decomposing Waldspurger's uniform local contraction theorem into elementary steps requires: (i) expressing the phase-aligned error $T_{x_0}(x) - x_0 = (C^* C)^{-1} C^* (P_M(C x) - C x_0)$ and decomposing the coordinate phase error $\operatorname{sign}(\langle x, a_j \rangle) |\langle x_0, a_j \rangle| - \langle x_0, a_j \rangle$ into small-angle indices ($|\langle h, a_j \rangle| \ll |\langle x_0, a_j \rangle|$) and large-phase-error indices; (ii) bounding the restricted singular values of $C$ and the operator norm of the linearized Jacobian on the tangent space $x_0^\perp$ uniformly over all $(x_0, x)$ using Gaussian concentration and $\varepsilon$-nets at $m \ge C n$; and (iii) controlling the tail contribution of large-phase-error coordinates by small-ball probability bounds to prove $\|T_{x_0}(x) - e^{i\phi} x_0\|_2 \le \rho \|x - e^{i\phi} x_0\|_2$ with $\rho < 1$.

## Depends on

- [Gerchberg–Saxton alternating projections and error-reduction monotonicity](gerchberg-saxton-alternating-projections.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)

## Proof depends on

- [Gerchberg–Saxton alternating projections and error-reduction monotonicity](gerchberg-saxton-alternating-projections.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)

## Sources

- I. Waldspurger, *Phase retrieval with random Gaussian sensing vectors by alternating projections*, IEEE Trans. Inform. Theory 64 (2018), 3301–3312, Theorem 2.1, [doi:10.1109/TIT.2018.2800663](https://doi.org/10.1109/TIT.2018.2800663).
- P. Netrapalli, P. Jain, and S. Sanghavi, *Phase retrieval using alternating minimization*, IEEE Trans. Signal Process. 63 (2015), 4814–4826, Theorem 3.1, [doi:10.1109/TSP.2015.2448516](https://doi.org/10.1109/TSP.2015.2448516).
