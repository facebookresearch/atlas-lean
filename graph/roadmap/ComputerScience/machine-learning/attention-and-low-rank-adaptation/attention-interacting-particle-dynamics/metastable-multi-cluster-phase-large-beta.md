# Do large-beta self-attention dynamics have metastable multi-cluster phases?

At large inverse temperature $\beta \gg 1$, continuous-time spherical self-attention collapses generically to a single cluster, while Geshkovski et al. pose as an open problem whether trajectories pass through long-lived metastable multi-cluster phases.

Let $d \ge 2$ and $n \ge 2$, and consider identity-value spherical self-attention (SA or USA) at large inverse temperature $\beta \gg 1$.

1. **Large-$\beta$ asymptotic consensus.** For every $d \ge 2$ and $\beta \ge C(d)\, n^2$ (Theorem 5.1 of Geshkovski et al., 2025) as well as for every $\beta \ge 0$ when $d \ge 3$ (Theorem 6.1), Lebesgue-almost every initial configuration on $(\mathbb{S}^{d-1})^n$ converges to a single consensus cluster as $t \to +\infty$.

2. **Open problem on dynamic metastability (Section 6.3, Problem 1).** Geshkovski, Letrouit, Polyanskiy, and Rigollet (2025, Section 6.3, Problem 1) ask: "Do the dynamics enter a transient metastable state, in the sense that for $\beta \gg 1$, all particles stay in the vicinity of $m < n$ clusters for long periods of time, before they all collapse to the final cluster $\{x^*\}$?" Karagodin, Polyanskiy, and Rigollet (NeurIPS 2024, Section 5) discuss partial analytical and numerical progress on multi-cluster metastable plateaus in the causal-attention setting.

## Expansion

A complete expansion splits this frontier umbrella into concrete planned leaves:

1. **Large-$\beta$ global consensus (Theorem 5.1 of Geshkovski et al., 2025).** Show that for $d \ge 2$ and $\beta \ge C(d) n^2$, almost every initialization converges to a single cluster.
2. **Inter-cluster coupling estimates.** Bound the softmax interaction weights between well-separated clusters under both SA and USA, following a source that states such a bound.
3. **Metastability plateau analysis (Problem 1).** Formalize settled partial results on transient multi-cluster persistence and cluster-merging timescales as they appear in the literature.

- Prove that for $d \ge 2$, $n \ge 2$ and $\beta > 0$, if every critical point of the finite-particle [interaction energy](spherical-attention-interaction-energy.md) $E_\beta$ on $(\mathbb{S}^{d-1})^n$ that is not a global maximum is a strict saddle point, meaning that the Hessian of $E_\beta$ there has a strictly positive eigenvalue, then for Lebesgue-almost every initial configuration the USA solution converges to a consensus configuration $x_1 = \cdots = x_n$ as $t \to +\infty$ (stated without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Theorem 5.1, Appendix B, p. 39).
- Prove that for $d \ge 2$ and $\beta > 0$, if $(x_1, \dots, x_n)$ is a critical point of $E_\beta$ at which the Hessian of $E_\beta$ has no strictly positive eigenvalue, then every $S \subseteq \{1, \dots, n\}$ satisfies $\sum_{i \in S} \sum_{j \notin S} g_d(\theta_{ij}) \ge 0$, where $\theta_{ij} \in [0, \pi]$ is given by $\cos\theta_{ij} = \langle x_i, x_j \rangle$ and $g_d(\zeta) = e^{\beta\cos\zeta}\bigl((d-1)\cos\zeta - \beta\sin^2\zeta\bigr)$ (stated without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Theorem 5.1, Appendix B, (B.3) and (B.4), pp. 40–41).
- Prove that for $d \ge 2$ and $\beta > 0$ the equation $\beta\sin^2\tau = (d-1)\cos\tau$ has a unique solution $\tau^*_{\beta,d} \in [0, \pi/2)$, and that $g_d(\tau) < 0$ for every $\tau \in [-\pi, \pi]$ with $|\tau| > \tau^*_{\beta,d}$ (stated without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Theorem 5.1, Appendix B, pp. 40–41).
- Prove that for $d \ge 2$, $n \ge 2$ and $\beta > 0$ with $(n-1)\tau^*_{\beta,d} < \pi/2$, if $x_1, \dots, x_n \in \mathbb{S}^{d-1}$ satisfy $\sum_{i \in S} \sum_{j \notin S} g_d(\theta_{ij}) \ge 0$ for every nonempty proper subset $S$ of $\{1, \dots, n\}$, then $\langle x_i, x_1 \rangle > 0$ for every $i$ (stated without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Theorem 5.1, Appendix B, pp. 40–41).
- Prove that for $d \ge 2$ and $\beta > 0$, a critical point $(x_1, \dots, x_n)$ of $E_\beta$ for which some $w \in \mathbb{S}^{d-1}$ satisfies $\langle x_i, w \rangle > 0$ for every $i$ has $x_1 = \cdots = x_n$ (Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Theorem 5.1, Appendix B, p. 40, applying Lemma 6.4, p. 21).
- Prove that for every $d \ge 2$ there is $C(d) > 0$ such that $(n-1)\tau^*_{\beta,d} < \pi/2$ for all $n \ge 2$ and $\beta \ge C(d)\, n^2$ (stated without proof in Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, proof of Theorem 5.1, Appendix B, p. 41).
- Prove that if the Hessian of $E_\beta$ at a critical point, for the canonical metric on $(\mathbb{S}^{d-1})^n$, has a strictly positive eigenvalue, then so does its Hessian for every Riemannian metric on $(\mathbb{S}^{d-1})^n$, so that the conclusion of the first step also holds for SA, which is a gradient ascent of $E_\beta$ for another Riemannian metric on $(\mathbb{S}^{d-1})^n$ ([Weighted-metric structure and Dobrushin Wasserstein stability of normalized self-attention](sa-non-gradient-and-wasserstein-stability.md)) (Geshkovski, Letrouit, Polyanskiy and Rigollet, 2025, arXiv:2312.10794v5, Remark B.1, Appendix B, pp. 41–42).
- Prove that for $d \ge 3$, $n \ge 2$ and $\beta \ge 0$, Lebesgue-almost every initial configuration in $(\mathbb{S}^{d-1})^n$ converges under SA or USA to a consensus configuration ([Non-consensus equilibria of spherical self-attention are strict saddles for d >= 3](non-consensus-equilibria-strict-saddles-d-ge-3.md)).

## Depends on

- [Exponential collapse of two non-antipodal tokens under self-attention](two-token-exponential-collapse-and-antipodal-instability.md)
- [Non-consensus equilibria of spherical self-attention are strict saddles for d >= 3](non-consensus-equilibria-strict-saddles-d-ge-3.md)

## Proof depends on

- [Exponential collapse of two non-antipodal tokens under self-attention](two-token-exponential-collapse-and-antipodal-instability.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)
- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Non-consensus equilibria of spherical self-attention are strict saddles for d >= 3](non-consensus-equilibria-strict-saddles-d-ge-3.md)
- [Weighted-metric structure and Dobrushin Wasserstein stability of normalized self-attention](sa-non-gradient-and-wasserstein-stability.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 5 (Theorem 5.1), Section 6 (Theorem 6.1), and Section 6.3 (Problem 1). <https://doi.org/10.1090/bull/1863>
- N. Karagodin, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 5. <https://doi.org/10.52202/079017-3673>
- arXiv:2312.10794v5 (2025), read (SHA-256 22312109a3b8f70fa18aade191973de6073836a73d982feb1bf8bf415dd6f0c9); published as Bull. Amer. Math. Soc. 62 (2025), 427–479.
