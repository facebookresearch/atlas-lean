# Overlap Gap Property and Lipschitz algorithmic barriers

The ensemble Overlap Gap Property (OGP) asserts that near-optimal solutions across correlated interpolated disorder paths avoid a forbidden overlap band uniformly, obstructing every stable or Lipschitz algorithm (including bounded-iteration AMP and low-degree polynomials).

Consider a sequence of random optimization objectives $H_N(\sigma; G_N)$ (such as a mixed $p$-spin spherical or Ising spin-glass Hamiltonian with i.i.d. Gaussian disorder $G_N$, or a planted inference log-likelihood) over a configuration space $\Sigma_N$ equipped with normalized overlap $R(\sigma, \sigma') = N^{-1}\langle \sigma, \sigma'\rangle \in [-1, 1]$. For an independent copy $G'_N$ of $G_N$, let $G_N(t) := \cos(\frac{\pi}{2} t)\, G_N + \sin(\frac{\pi}{2} t)\, G'_N$ (or Ornstein–Uhlenbeck interpolation $e^{-t} G_N + \sqrt{1 - e^{-2t}} G'_N$) denote the canonical correlation-preserving Gaussian interpolation path between $G_N$ and $G'_N$.

**Definition and Theorem (Ensemble / Branching Overlap Gap Property and Algorithmic Obstruction; Gamarnik, 2021; Huang–Sellke, 2025).**

1. (Uniform ensemble $m$-Overlap Gap Property ($m$-OGP).) The random landscape $H_N$ satisfies the *ensemble $m$-OGP* at energy threshold $\mu \in \mathbb{R}$ if there exist $0 \le \nu_1 < \nu_2 \le 1$, an integer $m \ge 2$, and a finite interpolation family $G_N^{(1)}, \dots, G_N^{(T)}$ along correlated Gaussian interpolation paths (with $T$ polynomial in $N$, or continuously for all correlation parameters $t_1, \dots, t_m$ along the path) such that:
   - (*Forbidden overlap band uniformly across correlated copies*): with probability $1 - e^{-\Omega(N)}$, simultaneously for **every** choice of indices $(j_1, \dots, j_m)$ along the interpolation family and every $m$-tuple $(\sigma^{(1)}, \dots, \sigma^{(m)}) \in \Sigma_N^m$ satisfying $N^{-1} H_N(\sigma^{(a)}; G_N^{(j_a)}) \ge \mu$ for all $1 \le a \le m$, it is impossible that $R(\sigma^{(a)}, \sigma^{(b)}) \in (\nu_1, \nu_2)$ for all $1 \le a < b \le m$;
   - (*Independent-endpoint chaos*): for independent copies ($t = 1$), any two $\mu$-optimal configurations have overlap $|R(\sigma, \sigma')| \le \nu_1$ with high probability.

   More generally, in the *branching OGP* of Huang–Sellke (2025), no ultrametric tree of correlated Gaussian copies achieves energy above the sharp algorithmic threshold $\mathrm{ALG}(\xi)$.

2. (Obstruction to Lipschitz / stable algorithms.) Suppose an optimization algorithm $\mathcal{A}_N : G_N \mapsto \sigma \in \Sigma_N$ is *stable* (for instance, $L$-Lipschitz in the disorder $G_N$ with $L = O(1)$, which encompasses bounded-iteration AMP, constant-time Langevin/gradient descent, and bounded-degree polynomials with high probability). If $H_N$ exhibits the uniform ensemble $m$-OGP (or branching OGP) at energy level $\mu$, then $\mathcal{A}_N$ cannot achieve energy density $\mu$ with high probability:

$$
\limsup_{N \to \infty} \mathbb{P}\biggl(\frac{1}{N}\, H_N\bigl(\mathcal{A}_N(G_N);\, G_N\bigr) \ge \mu\biggr) < 1
$$

(and for branching OGP on mixed $p$-spin glasses, Huang–Sellke (2025, Theorem 1.1) prove that every $L$-Lipschitz algorithm achieves energy at most $\mathrm{ALG}(\xi) + o(1)$, strictly below the zero-temperature ground-state energy $\mathrm{OPT}(\xi) = \lim_{\beta \to \infty} \beta^{-1} \lim_{N \to \infty} F_N(\beta^2 \xi, 0)$ whenever the zero-temperature Parisi measure exhibits an overlap gap).

3. (Unified picture of statistical-to-computational gaps.) Alongside the low-degree likelihood ratio method and AMP state-evolution spinodals, the OGP provides a rigorous geometric barrier explaining why polynomial-time algorithms stall strictly below information-theoretic and ground-state thresholds in high-dimensional disordered systems.

## Depends on

- [AMP Bayes-optimality and the spinodal hard-phase barrier](amp-bayes-optimality-and-hard-phase-barrier.md): AMP hard-phase barrier and algorithmic vs information-theoretic thresholds
- [Talagrand–Chen Parisi formula for mixed spherical p-spin models](../spherical-parisi-and-cavity-bridge/talagrand-chen-spherical-parisi-formula.md): spherical Parisi free energy whose zero-temperature limit yields the ground-state threshold $\mathrm{OPT}(\xi)$
- [The Parisi formula for the SK model](../sherrington-kirkpatrick-model/tendsto-free-energy-parisi.md): Ising SK Parisi formula whose zero-temperature limit gives the Ising ground-state benchmark

## Proof depends on

- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): concentration of overlaps of Lipschitz algorithms along interpolated disorder paths $G_N(t)$
- [Bayati–Montanari state evolution theorem for AMP](bayati-montanari-amp-state-evolution.md): verification that fixed-iteration AMP with Lipschitz denoisers is overlap-concentrated/stable

## Background

- [Low-degree conjecture](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-conjecture.md): low-degree likelihood ratio conjecture as a complementary algorithmic hardness framework
- [Low-degree threshold of the spiked Wigner model](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/spiked-wigner-low-degree-threshold.md): low-degree threshold for spiked Wigner detection
- [Low-degree hardness of tensor principal component analysis](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/tensor-pca-low-degree-hardness.md): low-degree hardness gap for spiked tensor PCA

## Expansion

Break into: (1) interpolation continuity lemma showing that for any $L$-Lipschitz algorithm $\mathcal{A}_N$, the overlap $t \mapsto R(\mathcal{A}_N(G_N), \mathcal{A}_N(G_N(t)))$ along an Ornstein–Uhlenbeck path $G_N(t) = e^{-t} G_N + \sqrt{1 - e^{-2t}} G'_N$ varies continuously from $1$ to $0$ and concentrates around its mean; (2) Ramsey / ultrametric tree construction extracting a forbidden $m$-tuple (or branching tree) of correlated copies whose overlaps fall in $(\nu_1, \nu_2)$ whenever $\mathcal{A}_N$ exceeds $\mu$; (3) multi-replica Guerra / Kac–Rice upper bound proving the uniform ensemble $m$-OGP (or branching OGP) above $\mathrm{ALG}(\xi)$ for mixed $p$-spin glasses with non-full-RSB zero-temperature Parisi measures.

## Sources

- D. Gamarnik, "The overlap gap property: A topological barrier to optimizing over random structures", *Proceedings of the National Academy of Sciences* 118 (2021), e2108492118, §§2–4, [doi:10.1073/pnas.2108492118](https://doi.org/10.1073/pnas.2108492118).
- B. Huang and M. Sellke, "Tight Lipschitz hardness for optimizing mean field spin glasses", *Communications on Pure and Applied Mathematics* 78 (2025), 60–119, Theorem 1.1, [doi:10.1002/cpa.22222](https://doi.org/10.1002/cpa.22222).
