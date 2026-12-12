# Lower bound for domain adaptation with invariant representations

For any representation and classifier, the sum of source and target errors is bounded below by a quantity that grows with the shift in label distributions and shrinks with the shift in representation distributions, so perfectly invariant representations force a joint-error cost under label shift.

**Theorem (lower bound for invariant-representation domain adaptation).** Let $\mathcal{D}_S$ and $\mathcal{D}_T$ be source and target distributions over $\mathcal{X} \times \{0, 1\}$, let $g : \mathcal{X} \to \mathcal{Z}$ be a measurable representation and $h : \mathcal{Z} \to \{0, 1\}$ a measurable hypothesis, and write $\mathcal{D}^Y_S, \mathcal{D}^Y_T$ for the label marginals and $\mathcal{D}^Z_S, \mathcal{D}^Z_T$ for the pushforwards of the input marginals under $g$. Let $d_{\mathrm{JS}}(P, Q) = \sqrt{D_{\mathrm{JS}}(P, Q)}$ be the Jensen–Shannon distance, and let $\varepsilon_S(h \circ g)$ and $\varepsilon_T(h \circ g)$ be the 0-1 errors on the two domains. If $d_{\mathrm{JS}}(\mathcal{D}^Y_S, \mathcal{D}^Y_T) \ge d_{\mathrm{JS}}(\mathcal{D}^Z_S, \mathcal{D}^Z_T)$, then

$$
\varepsilon_S(h \circ g) + \varepsilon_T(h \circ g) \ge \frac12 \Bigl( d_{\mathrm{JS}}(\mathcal{D}^Y_S, \mathcal{D}^Y_T) - d_{\mathrm{JS}}(\mathcal{D}^Z_S, \mathcal{D}^Z_T) \Bigr)^2 .
$$

In particular, if the representation is perfectly invariant, $\mathcal{D}^Z_S = \mathcal{D}^Z_T$, then every classifier $h$ on it satisfies $\varepsilon_S(h \circ g) + \varepsilon_T(h \circ g) \ge \frac12 d_{\mathrm{JS}}(\mathcal{D}^Y_S, \mathcal{D}^Y_T)^2$. This is a lower bound on the joint error of classifiers built on the representation; it does not compare optimal classifiers before and after alignment, and it does not say that the target error alone must increase.

## Expansion

The proof applies the triangle inequality for $d_{\mathrm{JS}}$ to the label laws and the laws of the predictions $\hat Y = h(g(X))$ in the two domains: $d_{\mathrm{JS}}(\mathcal{D}^Y_S, \mathcal{D}^Y_T) \le d_{\mathrm{JS}}(\mathcal{D}^Y_S, \mathcal{D}^{\hat Y}_S) + d_{\mathrm{JS}}(\mathcal{D}^{\hat Y}_S, \mathcal{D}^{\hat Y}_T) + d_{\mathrm{JS}}(\mathcal{D}^{\hat Y}_T, \mathcal{D}^Y_T)$. The middle term is at most $d_{\mathrm{JS}}(\mathcal{D}^Z_S, \mathcal{D}^Z_T)$ by the data-processing inequality for the measurable map $h$, and each outer term is at most the square root of the error in the corresponding domain, by a lemma of the source bounding the Jensen–Shannon distance between the laws of a binary label and its prediction. Rearranging and using $(\sqrt a + \sqrt b)^2 \le 2(a + b)$ gives the bound. Pages needed: the Jensen–Shannon distance and its triangle inequality, the data-processing inequality, and the bound of the Jensen–Shannon divergence by the 0-1 error for binary predictions.

## Depends on

- [H-Delta-H divergence and domain adaptation bound](../h-delta-h-divergence-and-domain-adaptation-bound.md)

## Proof depends on

- [H-Delta-H divergence and domain adaptation bound](../h-delta-h-divergence-and-domain-adaptation-bound.md)

## Sources

- H. Zhao, R. Tachet des Combes, K. Zhang and G. J. Gordon, *On learning invariant representations for domain adaptation*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 7523-7532, 2019; numbering of arXiv:1901.09453v2, Theorem 4.3. <https://arxiv.org/abs/1901.09453v2>
