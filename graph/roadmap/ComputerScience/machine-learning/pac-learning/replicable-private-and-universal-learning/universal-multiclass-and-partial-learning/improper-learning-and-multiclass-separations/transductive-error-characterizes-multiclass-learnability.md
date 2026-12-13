# Transductive error characterizes realizable multiclass PAC learnability

A multiclass hypothesis class $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ is realizably PAC learnable if and only if its transductive minimax error $\varepsilon_{\mathcal{H}}(m)$ vanishes, equivalently if and only if the worst-case one-inclusion hypergraph density $\mu_{\mathcal{H}}(m) / m$ tends to zero.

Let $\mathcal{X}$ be a countable domain, let $\mathcal{Y}$ be an arbitrary label space, and let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a nonempty multiclass hypothesis class with transductive minimax error $\varepsilon_{\mathcal{H}}(m)$ and maximal average hyperedge weight $\mu_{\mathcal{H}}(m)$.

Combining the factor-2 transductive sandwich $\frac{1}{2} \frac{\mu_{\mathcal{H}}(m)}{m} \le \varepsilon_{\mathcal{H}}(m) \le \frac{\mu_{\mathcal{H}}(m)}{m}$ (Daniely–Shalev-Shwartz Theorem 2) with the factor-$e$ equivalence between transductive and inductive PAC error (Section 3.3), the following are equivalent:

1. $\mathcal{H}$ is realizably PAC learnable.
2. $\lim_{m \to \infty} \varepsilon_{\mathcal{H}}(m) = 0$.
3. $\lim_{m \to \infty} \frac{\mu_{\mathcal{H}}(m)}{m} = 0$.

Furthermore, in the transductive setting the deterministic one-inclusion hypergraph predictor achieves expected error within a factor of $2$ of $\varepsilon_{\mathcal{H}}(m)$ for every $m \ge 2$.

## Depends on

- [Transductive factor-2 optimality of the one-inclusion hypergraph predictor](one-inclusion-transductive-minimax-optimality.md)
- [One-inclusion hypergraphs, orientations and out-degree](../list-learning-and-multiclass-pseudo-cubes/one-inclusion-hypergraph.md)

## Proof depends on

- [Transductive factor-2 optimality of the one-inclusion hypergraph predictor](one-inclusion-transductive-minimax-optimality.md)

## Sources

- A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 287–316, Section 3.3 and Theorem 2. <https://proceedings.mlr.press/v35/daniely14b.html>
