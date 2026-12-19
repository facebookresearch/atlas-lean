# Proof of the Kuramoto conjecture for the continuum Kuramoto model

Let $g$ be an even, continuous probability density on $\mathbb R$, strictly decreasing on $[0,\infty)$ (Chiba's convention for unimodality). In the continuum Kuramoto equation on the phase circle $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ with coupling $K>0$, let $\eta(t)$ be the mean of $e^{i\theta}$ over phase and frequency, $r(t)=|\eta(t)|$ and

$$
K_c=\frac{2}{\pi g(0)}.
$$

The incoherent state has uniform phase law at each frequency. The following statements distinguish its linear instability, nonlinear damping and the onset of a nonzero stationary order parameter.

1. **Above threshold.** For every $K>K_c$ incoherence is linearly unstable: the first-mode operator has a positive real eigenvalue, and a perturbation along its eigenvector gives an exponentially growing linearized order parameter. Chiba credits the linear instability result to Strogatz and Mirollo.
2. **Below threshold.** Let $g$ be the standard Gaussian density or a bounded rational density satisfying the assumptions above. For each $0<K<K_c$ there is $\delta>0$ such that $\eta(t)$ decays exponentially to zero whenever the initial phase probability law $h$ is independent of frequency and satisfies

    $$
    \left|\int_{\mathbb T}e^{ij\theta}h(d\theta)\right|\le\delta
    \quad\text{for every integer }j\ge1.
    $$

    The [weak stability statement](kuramoto-subcritical-damping.md) specifies the tested modes and how the smallness threshold depends on the test space.
3. **Nondegenerate bifurcation.** For the densities in part 2 with $g''(0)<0$, there exists $\varepsilon_0>0$ such that for $K_c<K<K_c+\varepsilon_0$ a branch of partially locked stationary states bifurcates from incoherence. Choose the phase so that the order parameter is positive real and the locked oscillators occupy the principal arcsine phase. The order-parameter modulus satisfies, as $K\downarrow K_c$,

    $$
    r_\infty(K)=\sqrt{\frac{-16}{\pi K_c^4 g''(0)}}\,\sqrt{K-K_c}+O(K-K_c).
    $$

The branch formula is not a convergence assertion for all small initial data.

For convergence $r(t)\to r_\infty(K)$, see the separate [local basin around the principal partially locked state](kuramoto-locked-basin.md), with its frequency regularity and perturbation norm. The [Lorentzian Ott–Antonsen reduction](kuramoto-lorentzian-onset.md) gives a separate description on an invariant family.

## Depends on

- [Continuum Kuramoto flow and order parameter](continuum-kuramoto-flow.md)
- [Incoherent stationary state](kuramoto-incoherence.md)
- [First-mode linearization](kuramoto-moment-hierarchy.md)
- [Principal partially locked measure](kuramoto-locked-measure.md)

## Proof depends on

- [A growing first mode above the Kuramoto threshold](kuramoto-growing-mode.md)
- [Subcritical damping in the nonlinear Kuramoto equation](kuramoto-subcritical-damping.md)
- [Center-manifold reduction for the Gaussian density](kuramoto-center-reduction.md)
- [Finite-dimensional test pairing for rational densities](kuramoto-test-pairing.md)
- [Mean-field Kuramoto critical coupling and square-root onset](../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/mean-field-kuramoto-critical-coupling.md)

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), 762–834, §1, Theorems 1.1–1.3, (2.1), start of §3, Corollary 3.6, §5.3, Theorem 6.1 and §7.5, Theorem 7.10, (7.81), (7.97)–(7.98) and Lemma 7.12. Part 3 uses the nondegenerate stationary branch, not the unrestricted initial-data claim.
- H. Dietert, B. Fernandez and D. Gérard-Varet, [Landau damping to partially locked states in the Kuramoto model](https://arxiv.org/abs/1606.04470v1), *Communications on Pure and Applied Mathematics* 71 (2018), §§1.1–1.2, Theorem 2.1, the discussion of incoherence after it, Corollary 2.2 and §6.1.
