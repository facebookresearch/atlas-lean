# Cobordism inequality for Rasmussen's s-invariant

If two smooth oriented knots $K_0$ and $K_1$ are connected by a smooth compact connected oriented cobordism $\Sigma \subset S^3 \times [0, 1]$ of genus $g(\Sigma)$, then $|s(K_1) - s(K_0)| \le 2 g(\Sigma)$.

**Theorem (Rasmussen 2010, Theorem 1 and Section 4).** Let $\Sigma : K_0 \to K_1$ be a compact connected oriented smoothly properly embedded surface of genus $g(\Sigma) \ge 0$ in $\mathbb{R}^3 \times [0, 1]$ (or $S^3 \times [0, 1]$) with boundary $(-K_0 \times \{0\}) \sqcup (K_1 \times \{1\})$, so that $\chi(\Sigma) = -2 g(\Sigma)$. Then

$$
|s(K_1) - s(K_0)| \le 2 g(\Sigma) = -\chi(\Sigma).
$$

In particular, if $K_0$ and $K_1$ are smoothly concordant (connected by a smooth embedded annulus of genus $g(\Sigma) = 0$), then $s(K_0) = s(K_1)$.

Indeed, by Rasmussen's cobordism theorem, $\Phi_\Sigma : H_{\mathrm{Lee}}^0(K_0) \to H_{\mathrm{Lee}}^0(K_1)$ is an isomorphism of filtered degree $\ge \chi(\Sigma) = -2g(\Sigma)$. Taking a class $\alpha \in H_{\mathrm{Lee}}^0(K_0) \setminus \{0\}$ with $s(\alpha) = s_{\max}(K_0)$ gives $s_{\max}(K_1) \ge s(\Phi_\Sigma(\alpha)) \ge s_{\max}(K_0) - 2g(\Sigma)$, hence $s(K_1) \ge s(K_0) - 2g(\Sigma)$. Turning $\Sigma$ upside down yields a connected cobordism $\overline{\Sigma} : K_1 \to K_0$ of the same genus $g(\Sigma)$, giving $s(K_0) \ge s(K_1) - 2g(\Sigma)$.

## Depends on

- [Smooth link cobordisms and elementary Morse pieces](../bar-natan-cobordisms/smooth-link-cobordism.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)

## Proof depends on

- [Cobordism-induced maps on Lee homology and canonical generators](lee-homology-cobordism-map-on-canonical-generators.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 4, Theorem 1, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
