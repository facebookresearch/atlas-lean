# Early-stopped DDPM guarantee in the bounded Lipschitz metric

There is a universal constant $C_4 > 0$ such that the following holds. Under the hypotheses of the [early-stopped DDPM guarantee in total variation](early-stopped-ddpm-total-variation-guarantee.md), let $B$ be the right-hand side of its bound on $\mathrm{TV}(p_{T - t}, q_t)$. Then the output law $p_{T - t}$ and the data distribution $q$ satisfy

$$
d_{\mathrm{BL}}(p_{T - t}, q) \le C_4 B + \varepsilon_{W_2},
$$

where $d_{\mathrm{BL}}$ is the [bounded Lipschitz metric](bounded-lipschitz-metric.md).

## Remarks

The source's claims beyond the statement above. Corollary 5 states: "Suppose that $q$ is supported on the ball of radius $R \ge 1$. Let $t \asymp \varepsilon_{W_2}^2/(\sqrt d\,(R \vee \sqrt d))$. Then, the output $p_{T-t}$ of the DDPM algorithm satisfies $d_{\mathrm{BL}}(p_{T-t}, q) \le \varepsilon$, provided that the step size $h$ is chosen appropriately according to Theorem 2 and $N = \widetilde\Theta(d^3 R^4 (R \vee \sqrt d)^4/\varepsilon^{10})$ and $\varepsilon_{\mathrm{score}} \le \widetilde O(\varepsilon_{\mathrm{TV}})$" (Section 3.2, p. 7).

## Depends on

- [Early-stopped DDPM guarantee in total variation for compactly supported data](early-stopped-ddpm-total-variation-guarantee.md)
- [Bounded Lipschitz metric](bounded-lipschitz-metric.md)

## Proof depends on

- [Early-stopped DDPM guarantee in total variation for compactly supported data](early-stopped-ddpm-total-variation-guarantee.md)
- [Total variation and Wasserstein bounds on the bounded Lipschitz metric](bounded-lipschitz-metric-upper-bounds.md)
- [Monotonicity of the Wasserstein distances in the exponent](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-mono.md)

## Expansion

The proof is $d_{\mathrm{BL}}(p_{T - t}, q) \le d_{\mathrm{BL}}(p_{T - t}, q_t) + d_{\mathrm{BL}}(q_t, q) \le C\, \mathrm{TV}(p_{T - t}, q_t) + W_1(q_t, q) \le C B + W_2(q_t, q)$, with $C$ the constant of the bounds on the bounded Lipschitz metric. Its first step is the triangle inequality for $d_{\mathrm{BL}}$, immediate from its definition as a supremum, which the graph does not state; a good expansion adds a page for it.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Section 3.2, Corollary 5 and the sentence before it, p. 7. <https://par.nsf.gov/servlets/purl/10502932> In arXiv:2209.11215v3 it is Corollary 4.
