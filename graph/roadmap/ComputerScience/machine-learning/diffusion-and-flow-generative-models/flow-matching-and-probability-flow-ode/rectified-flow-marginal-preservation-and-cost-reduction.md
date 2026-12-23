# Rectified flow marginal preservation and convex transport-cost reduction

The rectified flow ODE driven by $v^*(t, x) = \mathbb{E}[X_1 - X_0 \mid X_t = x]$ preserves the marginals of $X_t = (1-t) X_0 + t X_1$ and never increases expected convex transport cost $\mathbb{E}[c(Z_1 - Z_0)] \le \mathbb{E}[c(X_1 - X_0)]$.

Let $(X_0, X_1)$ be a coupling of two probability measures $(\pi_0, \pi_1)$ on $\mathbb{R}^d$ with finite second moments, and define the linear interpolation $X_t = (1 - t) X_0 + t X_1$ for $t \in [0, 1]$ with marginal law $\operatorname{Law}(X_t)$.

Define the conditional-expectation velocity field

$$
v^*(t, x) = \mathbb{E}\bigl[X_1 - X_0 \mid X_t = x\bigr],
$$

and suppose that $v^*$ is locally bounded and that the rectified flow ODE $\dot{Z}_t = v^*(t, Z_t)$ initialized at $Z_0 \sim \pi_0$, read as the integral equation $Z_t = Z_0 + \int_0^t v^*(s, Z_s)\,ds$ for every $t \in [0, 1]$, has exactly one solution $(Z_t)_{t \in [0, 1]}$ (Liu, Gong, and Liu call such a coupling rectifiable: Definitions 3.2 and 3.4 of arXiv:2209.03003v1). For $x$ outside the support of $X_t$ this conditional expectation is undefined, and there Liu, Gong, and Liu give $v^*(t, x)$ an arbitrary value, for instance $0$ (Definition 3.1 of the same version). Here $v^*$ is a jointly Borel version, that is, a Borel function on $[0, 1] \times \mathbb{R}^d$ with $v^*(t, X_t) = \mathbb{E}[X_1 - X_0 \mid X_t]$ almost surely for every $t \in [0, 1]$, and the uniqueness is that of the path on the whole interval: for $\pi_0$-almost every $x \in \mathbb{R}^d$ exactly one continuous $z : [0, 1] \to \mathbb{R}^d$ satisfies $z(t) = x + \int_0^t v^*(s, z(s))\,ds$ for every $t \in [0, 1]$, and $(Z_t)_{t \in [0, 1]}$ is this path for $x = Z_0$.

1. **Marginal preservation (Liu, Gong, and Liu, Theorem D.3).** For every $t \in [0, 1]$, $\operatorname{Law}(Z_t) = \operatorname{Law}(X_t)$; in particular, $(Z_0, Z_1)$ is a valid coupling of $(\pi_0, \pi_1)$.
2. **Convex transport-cost non-increase (Theorem D.5).** For every convex cost function $c : \mathbb{R}^d \to \mathbb{R}$ with $c(X_1 - X_0)$ integrable,

    $$
    \mathbb{E}\bigl[c(Z_1 - Z_0)\bigr] \le \mathbb{E}\bigl[c(X_1 - X_0)\bigr].
    $$

In arXiv:2209.03003v1 items 1 and 2 are Theorems 3.3 and 3.5 of Section 3, with the proofs sketched here. For marginal preservation, Liu, Gong, and Liu check, using $v^*(t, X_t) = \mathbb{E}[X_1 - X_0 \mid X_t]$, that $\frac{d}{dt}\mathbb{E}[h(X_t)] = \mathbb{E}[\nabla h(X_t)^\top v^*(t, X_t)]$ for every test function $h \in C_c^1(\mathbb{R}^d)$, which means that $\operatorname{Law}(X_t)$ is a distributional solution of the continuity equation with velocity $v^*$. They note that $\operatorname{Law}(Z_t)$ solves the same equation from the same initial law, so that the two laws agree if this equation has only one solution, and they say that this holds exactly when the ODE has only one solution, with a reference to Corollary 1.3 of Kurtz (not read; unverified) and to Theorem 4.1 of Ambrosio and Crippa (not read; unverified). In the authors' copy of the lecture notes of Ambrosio and Crippa this step is Theorem 9 of Section 4, proved there with the superposition principle (Theorem 12 of that copy), and here it runs as follows. With $|\cdot|$ the Euclidean norm, Jensen's inequality for conditional expectations gives $\int_0^1 \mathbb{E}|v^*(t, X_t)|\,dt \le \mathbb{E}|X_1 - X_0|$, which is finite because $\pi_0$ and $\pi_1$ have finite second moments. So the superposition principle gives a probability measure $\eta$ on $C([0, 1]; \mathbb{R}^d)$ that is carried by the solutions of the integral equation and whose image under $\gamma \mapsto \gamma(t)$ is $\operatorname{Law}(X_t)$ for every $t \in [0, 1]$. The starting points $\gamma(0)$ have law $\pi_0$, so by the uniqueness hypothesis $\eta$-almost every path is the only solution from its starting point. Hence $\eta$ is the law of the path $(Z_t)_{t \in [0, 1]}$, and $\operatorname{Law}(X_t) = \operatorname{Law}(Z_t)$ for every $t \in [0, 1]$. Cost reduction applies Jensen's inequality twice — first to time averaging $Z_1 - Z_0 = \int_0^1 v^*(t, Z_t)\, dt$, then to the conditional expectation defining $v^*$:

$$
\mathbb{E}[c(Z_1 - Z_0)] \le \int_0^1 \mathbb{E}[c(v^*(t, Z_t))]\, dt = \int_0^1 \mathbb{E}[c(\mathbb{E}[X_1 - X_0 \mid X_t])]\, dt \le \mathbb{E}[c(X_1 - X_0)].
$$

## Depends on

- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)
- [Marginal velocity field generates the marginal probability path](marginal-velocity-field-generates-marginal-path.md)

## Proof depends on

- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)
- [Marginal velocity field generates the marginal probability path](marginal-velocity-field-generates-marginal-path.md)
- [Distributional solutions of the continuity equation](../../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md)
- [Ambrosio's superposition principle for the continuity equation](../../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/superposition-principle-continuity-equation.md)

## Sources

- X. Liu, C. Gong, and Q. Liu, *Flow straight and fast: learning to generate and transfer data with rectified flow*, Eleventh International Conference on Learning Representations (ICLR 2023), Section 3 and Appendix D (Theorems D.3 and D.5) (not read; unverified); arXiv:2209.03003v1 (2022; the version read), Section 3, Definitions 3.1, 3.2 and 3.4 and Theorems 3.3 and 3.5 with their proofs, pp. 12 to 14. <https://openreview.net/forum?id=XVjTT1nw5z>
- L. Ambrosio and G. Crippa, *Existence, uniqueness, stability and differentiability properties of the flow associated to weakly differentiable vector fields*, in *Transport Equations and Multi-D Hyperbolic Conservation Laws*, Lecture Notes of the Unione Matematica Italiana 5, Springer (2008), pp. 3–57 (not read; unverified); the authors' copy (the version read), Section 4, Theorems 9 and 12. <https://cvgmt.sns.it/paper/543/>
