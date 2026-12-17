# Quantum unique ergodicity and Kolmogorov–Sinai entropy bounds

While quantum ergodicity allows an exceptional density-zero subsequence of eigenfunctions, Rudnick and Sarnak conjectured that on negatively curved closed manifolds every semiclassical defect measure of Laplace eigenfunctions is Liouville measure; arithmetic QUE (Lindenstrauss) and positive entropy bounds (Anantharaman–Nonnenmacher) establish major theorems toward this frontier.

1. **Quantum Unique Ergodicity (Rudnick–Sarnak conjecture).** On a closed smooth Riemannian manifold $(M, g)$ of strictly negative sectional curvature, $\mu_L$ is conjectured to be the *unique* semiclassical defect measure of sequences of normalized Laplace eigenfunctions.
2. **Arithmetic QUE (Lindenstrauss).** On a compact arithmetic hyperbolic surface $\Gamma \backslash \mathbb{H}^2$, every sequence of normalized joint eigenfunctions of $-\Delta$ and the Hecke operators has unique semiclassical defect measure $\mu_L$.
3. **Half-delocalization entropy bound (Anantharaman–Nonnenmacher).** On any closed smooth $n$-dimensional Anosov Riemannian manifold $(M, g)$ (in particular, any closed manifold of negative sectional curvature), every semiclassical defect measure $\mu$ of normalized Laplace eigenfunctions satisfies the Kolmogorov–Sinai entropy lower bound

$$
h_{\mathrm{KS}}(\mu) \ge \sum_{j=1}^{n-1} \lambda_j^+(\mu) - \frac{n - 1}{2} \lambda_{\max}
$$

where $\lambda_1^+(\mu), \dots, \lambda_{n-1}^+(\mu)$ are the positive Lyapunov exponents of the geodesic flow with respect to $\mu$ and $\lambda_{\max}$ is the maximal expansion rate of the unstable foliation; in constant negative curvature $-1$,

$$
h_{\mathrm{KS}}(\mu) \ge \frac{n - 1}{2},
$$

ruling out pure scar concentration on closed geodesics (which have zero entropy).

## Expansion

1. **Entropy lower bound.** The quantum partition and its Schrödinger refinement supply the operator construction associated with the partition on the unit cotangent bundle. The weighted operator-matrix inequality supplies the Maassen–Uffink input. The remaining steps are to connect that inequality to the energy-localized refinements, establish the hyperbolic dispersive estimate (Theorem 2.7), and use subadditivity of dynamical entropy via quantum pressure subadditivity (Proposition 2.9) and the passage to classical entropy (§2.2.8). Theorem 2.7 covers refinement lengths $n\le n_E$, where $n_E$ is the paper's integer Ehrenfest cutoff in (2.10); the proof uses no dynamics beyond twice the Ehrenfest time. This route yields Theorem 1.2, equation (1.2), whose constant-curvature specialization (1.3) agrees with the stated bound. It does not give the stronger variable-curvature bound stated here. A separate remaining step is the modified symmetric dispersive estimate from the subsequent joint work of Anantharaman, Koch, and Nonnenmacher, together with its use in deriving the bound reported in (1.4).
2. **Arithmetic QUE.** The tree ball-mass lemma supplies the local estimate used in the recurrence proof. The remaining steps are the Hecke algebra action on $L^2(\Gamma\backslash\mathrm{PSL}_2(\mathbb R))$, the passage from Hecke eigenfunction limits to leafwise recurrence (Theorem 8.1 and Corollary 8.2), positive entropy of the diagonal-flow ergodic components of arithmetic quantum limits, and diagonal-flow measure rigidity (Theorems 7.1 and 1.1).

## Depends on


- [Quantum ergodicity theorem (Shnirelman–Zelditch–Colin de Verdière)](quantum-ergodicity-shnirelman-zelditch-colin-de-verdiere.md)
- [Support and Hamiltonian flow invariance of semiclassical defect measures](support-and-hamiltonian-invariance-of-defect-measures.md)
- [Kolmogorov–Sinai entropy](../../../Dynamics/ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on


- [Quantum ergodicity theorem (Shnirelman–Zelditch–Colin de Verdière)](quantum-ergodicity-shnirelman-zelditch-colin-de-verdiere.md)
- [Semiclassical Egorov theorem](semiclassical-egorov-theorem.md)
- [Quantum partition of unity](quantum-partition-of-unity.md)
- [Schrödinger refinement preserves a quantum partition of unity](schrodinger-quantum-partition-refinement.md)
- [Weighted entropic uncertainty for operator matrices](weighted-entropic-uncertainty.md)
- [Ball mass of an adjacency eigenfunction on a Hecke tree](hecke-tree-eigenfunction-ball-mass.md)

## Sources

- Zeév Rudnick and Peter Sarnak, "The behaviour of eigenstates of arithmetic hyperbolic manifolds", *Communications in Mathematical Physics* **161** (1994), 195–213, [DOI: 10.1007/bf02099418](https://doi.org/10.1007/bf02099418).
- Elon Lindenstrauss, "Invariant measures and arithmetic quantum unique ergodicity", *Annals of Mathematics* **163** (2006), 165–219, [DOI: 10.4007/annals.2006.163.165](https://doi.org/10.4007/annals.2006.163.165).
- Nalini Anantharaman and Stéphane Nonnenmacher, "Half-delocalization of eigenfunctions for the Laplacian on an Anosov manifold", *Annales de l'Institut Fourier* **57** (2007), 2465–2523, [DOI: 10.5802/aif.2340](https://doi.org/10.5802/aif.2340).
