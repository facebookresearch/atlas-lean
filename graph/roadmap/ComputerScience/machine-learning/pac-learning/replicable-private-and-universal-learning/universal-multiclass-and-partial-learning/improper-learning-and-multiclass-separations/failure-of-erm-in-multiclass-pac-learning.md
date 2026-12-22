# Failure of empirical risk minimization in multiclass PAC learning

In multiclass classification over infinite label sets, the ERM principle breaks down completely: there exists a hypothesis class $\mathcal{H}_{\mathcal{X}}$ of Natarajan dimension $1$ for which a good ERM learns in $O(\frac{1}{\varepsilon} \log(1/\delta))$ samples while a bad ERM fails at every sample size.

Let $\mathcal{X}$ be a countably infinite domain, let $\mathcal{P}_f(\mathcal{X})$ denote the collection of all finite and co-finite subsets of $\mathcal{X}$, and set the label space $\mathcal{Y} = \mathcal{P}_f(\mathcal{X}) \cup \{*\}$. For each $A \in \mathcal{P}_f(\mathcal{X})$, define $f_A : \mathcal{X} \to \mathcal{Y}$ by $f_A(x) = A$ if $x \in A$ and $f_A(x) = *$ otherwise, and let $\mathcal{H}_{\mathcal{X}} = \{f_A : A \in \mathcal{P}_f(\mathcal{X})\}$ (Daniely–Sabato–Ben-David–Shalev-Shwartz, Example 1).

Then $\mathrm{Ndim}(\mathcal{H}_{\mathcal{X}}) = 1$ while $\mathrm{Gdim}(\mathcal{H}_{\mathcal{X}}) = \infty$, and:

1. **Good ERM succeeds.** The ERM rule $\mathcal{A}_{\mathrm{good}}$ that outputs $f_\emptyset$ whenever every observed label is $*$ (and $f_A$ whenever a label $A \ne *$ appears) learns $\mathcal{H}_{\mathcal{X}}$ with realizable sample complexity at most $\frac{1}{\varepsilon} \log(1/\delta)$.
2. **Bad ERM fails.** The ERM rule $\mathcal{A}_{\mathrm{bad}}$ that, upon observing $S_m = \{(x_1, *), \dots, (x_m, *)\}$, outputs the co-finite hypothesis $f_{\{x_1, \dots, x_m\}^c}$ (whose support avoids the observed points labeled $*$ and disagrees with $f_\emptyset$ on every unseen point) is a valid empirical risk minimizer, yet for every $m \ge 1$ fails to PAC learn $\mathcal{H}_{\mathcal{X}}$.

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Natarajan, DS and graph dimensions compared](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajan-ds-and-graph-dimensions.md)
- [ERM learner](../../../empirical-risk-minimization/is-ermlearner.md)

## Proof depends on

- [Natarajan, DS and graph dimensions compared](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/natarajan-ds-and-graph-dimensions.md)
- [Graph dimension of a multiclass concept class](../../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/multiclass-learning-dimensions/graph-dimension.md)

## Sources

- A. Daniely, S. Sabato, S. Ben-David, and S. Shalev-Shwartz, *Multiclass learnability and the ERM principle*, Journal of Machine Learning Research 16(72) (2015), 2377–2404, Example 1, Claim 1 and Corollary 8. <https://jmlr.org/papers/v16/daniely15a.html>
