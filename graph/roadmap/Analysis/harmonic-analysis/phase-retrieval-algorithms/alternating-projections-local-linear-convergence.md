# Local linear convergence of alternating projections for Gaussian phase retrieval

For $m \ge C n$ independent complex Gaussian measurement vectors in $\mathbb{C}^n$, the classical Gerchberg–Saxton alternating-projections map is with high probability a uniform contraction in the quotient metric on a constant-radius neighborhood of a fixed target signal $x_0$, guaranteeing local linear convergence without resampling.

Let $a_1, \dots, a_m \in \mathbb{C}^n$ be independent complex standard Gaussian measurement vectors $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ with analysis operator $(C x)_j = \langle x, a_j \rangle$, fix $x_0 \in \mathbb{C}^n \setminus \{0\}$, independent of the measurement vectors, let $b = |C x_0|$, $P_M(z) = b \odot \operatorname{phase}(z)$ and $d_\sim(x, y) = \inf_{\phi \in \mathbb{R}} \|x - e^{i\phi} y\|_2$, and let $T_{x_0}(x) = (C^* C)^{-1} C^* P_M(C x)$ denote one Gerchberg–Saxton alternating-projections step.

There exist universal positive constants $C, c_1, \gamma, \varepsilon > 0$ and a contraction factor $\rho \in (0, 1)$ such that whenever $m \ge C n$, with probability at least $1 - c_1 e^{-\gamma m}$, for every iterate $x \in \mathbb{C}^n$ satisfying $d_{\sim}(x, x_0) \le \varepsilon \|x_0\|_2$,

$$
d_{\sim}\bigl(T_{x_0}(x),\, x_0\bigr) \le \rho\,d_{\sim}(x, x_0).
$$

Consequently, any initialization inside the local basin $d_\sim(z_0, x_0) \le \varepsilon \|x_0\|_2$ converges geometrically to $x_0$ up to global phase.

## Depends on

- [Gerchberg–Saxton alternating projections and error-reduction monotonicity](gerchberg-saxton-alternating-projections.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)

## Proof depends on

- [Gerchberg–Saxton alternating projections and error-reduction monotonicity](gerchberg-saxton-alternating-projections.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)
- [Scalar phase perturbation bound](scalar-phase-perturbation-bound.md)
- [Gaussian measurement mass on large-perturbation coordinates](gaussian-measurement-mass-on-large-perturbation-coordinates.md)
- [Phase-aligned imaginary part on the orthogonal Gaussian sensing range](phase-aligned-imaginary-part-on-orthogonal-gaussian-sensing-range.md)

## Expansion

The scalar phase perturbation bound splits the error in the magnitude projection into two terms. The large-perturbation coordinate estimate controls the exceptional coordinates, and the phase-aligned imaginary-part estimate controls the other term on sensing-range vectors orthogonal to the target measurements (Waldspurger, [arXiv:1609.03088v1](https://arxiv.org/pdf/1609.03088v1), §3.1, equation (8) and Lemmas 3.2–3.4). The proof still needs the Gaussian singular-value bound (Proposition 3.5) and the argument that uses it to transfer those estimates through the pseudoinverse to a uniform signal-space contraction (equations (9)–(12) and the conclusion of Theorem 3.1).

## Sources

- I. Waldspurger, *Phase retrieval with random Gaussian sensing vectors by alternating projections*, IEEE Trans. Inform. Theory 64 (2018), 3301–3312, Theorem 2.1, [doi:10.1109/TIT.2018.2800663](https://doi.org/10.1109/TIT.2018.2800663).
- P. Netrapalli, P. Jain, and S. Sanghavi, *Phase retrieval using alternating minimization*, IEEE Trans. Signal Process. 63 (2015), 4814–4826, Theorem 3.1, [doi:10.1109/TSP.2015.2448516](https://doi.org/10.1109/TSP.2015.2448516).
