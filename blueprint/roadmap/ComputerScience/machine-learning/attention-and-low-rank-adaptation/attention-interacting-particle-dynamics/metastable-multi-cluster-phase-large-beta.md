# Do large-beta self-attention dynamics have metastable multi-cluster phases?

At large inverse temperature $\beta \gg 1$, continuous-time spherical self-attention collapses generically to a single cluster, while Geshkovski et al. pose as an open problem whether trajectories pass through long-lived metastable multi-cluster phases.

Let $d \ge 2$ and $n \ge 2$, and consider identity-value spherical self-attention (SA or USA) at large inverse temperature $\beta \gg 1$.

1. **Large-$\beta$ asymptotic consensus.** For every $d \ge 2$ and $\beta \ge C(d)\, n^2$ (Theorem 5.1 of Geshkovski et al., 2025) as well as for every $\beta \ge 0$ when $d \ge 3$ (Theorem 6.1), Lebesgue-almost every initial configuration on $(\mathbb{S}^{d-1})^n$ converges to a single consensus cluster as $t \to +\infty$.

2. **Open problem on dynamic metastability (Section 6.3, Problem 1).** Geshkovski, Letrouit, Polyanskiy, and Rigollet (2025, Section 6.3, Problem 1) ask: "Do the dynamics enter a transient metastable state, in the sense that for $\beta \gg 1$, all particles stay in the vicinity of $m < n$ clusters for long periods of time, before they all collapse to the final cluster $\{x^*\}$?" Karagodin, Polyanskiy, and Rigollet (NeurIPS 2024, Section 5) discuss partial analytical and numerical progress on multi-cluster metastable plateaus in the causal-attention setting.

## Expansion

A complete expansion splits this frontier umbrella into concrete planned leaves:

1. **Large-$\beta$ global consensus (Theorem 5.1 of Geshkovski et al., 2025).** Show that for $d \ge 2$ and $\beta \ge C(d) n^2$, almost every initialization converges to a single cluster.
2. **Inter-cluster coupling estimates.** Quantify the exponentially small $O(e^{-\beta\delta})$ interaction weights between well-separated clusters under both SA and USA.
3. **Metastability plateau analysis (Problem 1).** Formalize settled partial results on transient multi-cluster persistence and cluster-merging timescales as they appear in the literature.

## Depends on

- [Exponential collapse and antipodal instability for two-token self-attention](two-token-exponential-collapse-and-antipodal-instability.md)
- [Non-consensus equilibria of spherical self-attention are strict saddles for d >= 3](non-consensus-equilibria-strict-saddles-d-ge-3.md)

## Proof depends on

- [Exponential collapse and antipodal instability for two-token self-attention](two-token-exponential-collapse-and-antipodal-instability.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 5 (Theorem 5.1), Section 6 (Theorem 6.1), and Section 6.3 (Problem 1). <https://doi.org/10.1090/bull/1863>
- N. Karagodin, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 5. <https://doi.org/10.52202/079017-3673>
