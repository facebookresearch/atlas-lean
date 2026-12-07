# Metastable multi-cluster phases in large-beta self-attention

At large inverse temperature $\beta \gg 1$, continuous-time spherical self-attention still collapses generically to a single cluster, yet separated clusters experience exponentially small $O(e^{-\beta\delta})$ interactions that induce long metastable multi-cluster plateaus.

Let $d \ge 2$ and $n \ge 2$, and consider identity-value spherical self-attention (SA or USA) at large inverse temperature $\beta \gg 1$.

Under the large-$\beta$ analysis of Geshkovski, Letrouit, Polyanskiy, and Rigollet (NeurIPS 2023; Bull. AMS 2025, Sections 1.3 and 5):

1. **Large-$\beta$ asymptotic consensus.** For $d = 2$ and sufficiently large $\beta$ (Theorem 5.1 of Geshkovski et al., 2025) as well as for every $\beta \ge 0$ when $d \ge 3$ (Theorem 6.1), Lebesgue-almost every initial configuration on $(\mathbb{S}^{d-1})^n$ still converges to a single consensus cluster as $t \to +\infty$.

2. **Exponentially small inter-cluster coupling and metastability.** When tokens partition into $k \ge 2$ localized clusters of small angular diameter separated by inner-product gap $\delta > 0$, the softmax weights between distinct clusters are bounded by $O(e^{-\beta\delta})$, creating long-lived multi-cluster quasi-equilibria prior to eventual collapse.

## Expansion

A complete expansion splits this frontier umbrella into concrete planned leaves:

1. **Inter-cluster interaction bound.** Bound the velocity of separated clusters of diameter $\eta$ and separation $\delta$ by $O(e^{-\beta(\delta - 2\eta)})$ under both SA and USA.
2. **Exponentially long plateau lower bound.** Prove that a configuration initialized in well-separated balls of radius $\eta$ remains near $k$ clusters for time $T(\beta) \ge c_1 e^{c_2 \beta}$ via Grönwall bounds.
3. **Large-$\beta$ global consensus on $\mathbb{S}^1$ (Theorem 5.1 of Geshkovski et al., 2025).** Show that for $d = 2$ and $\beta \ge C n^2$, almost every initialization eventually leaves every $k \ge 2$ cluster plateau and converges to a single point.
4. **Pairwise cluster-merging timescale.** Quantify the merge time between the two closest clusters in terms of their angular separation and cluster masses.

## Depends on

- [Exponential collapse and antipodal instability for two-token self-attention](two-token-exponential-collapse-and-antipodal-instability.md)
- [Non-consensus equilibria of spherical self-attention are strict saddles for d >= 3](non-consensus-equilibria-strict-saddles-d-ge-3.md)

## Proof depends on

- [Exponential collapse and antipodal instability for two-token self-attention](two-token-exponential-collapse-and-antipodal-instability.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 1.3 and Section 5 (Theorem 5.1 and metastability). <https://doi.org/10.1090/bull/1863>
- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *The emergence of clusters in self-attention dynamics*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), Section 3–4. <https://proceedings.neurips.cc/paper_files/paper/2023/hash/b2b3e1d9840eba17ad9bbf073e009afe-Abstract-Conference.html>
