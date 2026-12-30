# Compactness of the semigeostrophic time steps

Let $\Omega\subset\mathbb R^3$ be bounded, open and convex, of volume one. Let $P_0$ be bounded and convex on a ball containing $\overline\Omega$, and suppose $(\nabla P_0)_\#\lambda_\Omega=\nu_0\,dX$ for a compactly supported density $\nu_0\in L^p(\mathbb R^3)$, $1<p<\infty$. Here $\lambda_\Omega$ is volume restricted to $\Omega$. Fix $T>0$ and $x_*\in\Omega$.

Take a positive integer $N$, $h=T/N$ and a standard spatial mollifier $\eta_h$ at scale $h$. Start with $\nu^h(0)=\eta_h*\nu_0$. For $0\le k<N$ let $P^h_k$ be the convex transport potential normalized by

$$
(\nabla P^h_k)_\#\lambda_\Omega=\nu^h(kh)\,dX,\qquad P^h_k(x_*)=P_0(x_*).
$$

Use the conjugate over $\Omega$ and set, on the step $kh\le t<(k+1)h$,

$$
Q^h_t=\eta_h*(P^h_k)^*,\qquad
w^h_t(X)=J(X-\nabla Q^h_t(X)),\qquad J(a_1,a_2,a_3)=(-a_2,a_1,0).
$$

Here $\nu^h$ evolves by $\partial_t\nu^h+\nabla_X\cdot(\nu^h w^h)=0$ on each step with the preceding endpoint value as initial datum.

For steps tending to zero, there is a subsequence $h_j\to0$, a density $\nu$ and convex $P_t$ with $(\nabla P_t)_\#\lambda_\Omega=\nu_t\,dX$ and $P_t(x_*)=P_0(x_*)$ such that:

- All the densities $\nu^{h_j}_t$ have support in a common ball and uniformly bounded $L^p$ norms.
- $\nu^{h_j}\rightharpoonup\nu$ weakly in $L^p((0,T)\times\mathbb R^3)$ and $\nu^{h_j}_t\rightharpoonup\nu_t$ weakly in $L^p(\mathbb R^3)$ for every $0\le t<T$.
- For every such $t$, $Q^{h_j}_t\to P_t^*$ locally uniformly on $\mathbb R^3$ and $\nabla Q^{h_j}_t\to\nabla P_t^*$ Lebesgue-almost everywhere there.
- The fluxes converge weakly in $L^p((0,T)\times\mathbb R^3;\mathbb R^3)$:

    $$
    \nu^{h_j}w^{h_j}\rightharpoonup\nu J(\mathrm{id}-\nabla P^*).
    $$

## Depends on

- [Dual transport and conjugate potential](semigeostrophic-dual-system.md)
- [Standard spatial mollifier](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)

## Proof depends on

- [Transport by a bounded volume-preserving flow](transport-by-volume-preserving-flow.md), for the cut-off step velocities
- [Brenier's theorem](../../../MeasureTheory/optimal-transport/brenier-s-theorem/brenier.md)
- [Stability of optimal maps from a fixed volume measure](semigeostrophic-optimal-map-stability.md)
- [Wasserstein convergence and moments](../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-convergence/tendsto-wasserstein-iff.md)
- [Tightness and weak compactness of probabilities](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Banach–Alaoglu compactness](../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)

## Expansion

The estimates to separate out are the uniform time modulus in $W_1$ on the frozen-velocity steps and compactness of the normalized conjugate potentials under weak density convergence.

## Sources

- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, proof of Theorem 2.1, pp. 4–6, (2.18)–(2.32) and Lemma 2.3; proof of Proposition 2.11, pp. 13–14, just before (2.64) for gradient convergence and (2.66)–(2.69) for the cut-off flows and the initial norm bound. This is the convex, unit-volume case, with a uniform norm bound rather than an identity with the norm before smoothing.
