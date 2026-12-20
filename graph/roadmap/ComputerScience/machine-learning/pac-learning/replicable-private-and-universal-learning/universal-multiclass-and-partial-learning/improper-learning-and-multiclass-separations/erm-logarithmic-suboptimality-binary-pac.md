# Logarithmic suboptimality of empirical risk minimization in binary realizable PAC

For every VC dimension $d \ge 2$, there exists a binary hypothesis class of VC dimension $d$ and a valid empirical risk minimizer whose realizable PAC sample complexity is $\Omega\bigl(\frac{d \log(1/\varepsilon) + \log(1/\delta)}{\varepsilon}\bigr)$, strictly worse by a $\log(1/\varepsilon)$ factor than the optimal improper rate.

Let $d \ge 2$ be an integer. There exists a fixed binary concept class $\mathcal{H} \subseteq \{0, 1\}^{\mathcal{X}}$ of VC dimension $d$ (on a countably infinite domain $\mathcal{X}$, taking subsets of cardinality at most $d$) and an empirical risk minimizer $\mathcal{A}_{\mathrm{ERM}}$ outputting a zero-empirical-error hypothesis in $\mathcal{H}$ such that for every $\varepsilon \in (0, 1/8)$ and $\delta \in (0, 1/8)$, there exists an $\mathcal{H}$-realizable distribution $D_\varepsilon$ requiring

$$
n \ge c \, \frac{d \log(1/\varepsilon) + \log(1/\delta)}{\varepsilon}
$$

samples to achieve $\mathbb{P}_{S \sim D_\varepsilon^n}(L_{D_\varepsilon}(\mathcal{A}_{\mathrm{ERM}}(S)) \le \varepsilon) \ge 1 - \delta$, where $c > 0$ is a universal constant.

By contrast, improper learners such as Hanneke's majority-of-ERMs rule attain $O((d + \log(1/\delta))/\varepsilon)$ on the very same class $\mathcal{H}$.

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Optimal sample complexity of realizable PAC learning](../../../sample-complexity-dimensions-compression-and-occam-bounds/optimal-sample-complexity-of-realizable-pac-learning.md)
- [ERM learner](../../../empirical-risk-minimization/is-ermlearner.md)

## Proof depends on

- [The fundamental theorem of PAC learning](../../../sample-complexity-dimensions-compression-and-occam-bounds/is-paclearnable-realizable-family-iff-ha.md)
- [Shattering lower bound for PAC learning](../../../../generalization-bounds-and-concentration/shattering-lower-bound-for-pac-learning.md)

## Sources

- P. Auer and R. Ortner, *A new PAC bound for intersection-closed concept classes*, Machine Learning 66(2–3) (2007), 151–163, Section 1 and Theorem 4. <https://doi.org/10.1007/s10994-006-8638-3>
- S. Hanneke, *The optimal sample complexity of PAC learning*, Journal of Machine Learning Research 17(38) (2016), 1–15, Section 1. <https://jmlr.org/papers/v17/15-389.html>
