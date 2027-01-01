# Selective false discovery rate and the TreeBH procedure

TreeBH returns the set of hypotheses rejected through level $L \ge 0$ of a finite [hypothesis tree](../../../../Probability/not-yet-classified/part-17/tree-bh/hypothesis-tree.md). The root is at level zero. Give each vertex $i$ a real $p$-value $p_i$, each level $n$ a real target $q^{(n)}$, and choose whether to test the root.

1. Start with the root alone if it is not tested or if $p_{\mathrm{root}} \le q^{(0)}$. Otherwise start with the empty set.
2. For $n = 0, \ldots, L-1$, keep all previous rejections. For each [rejected vertex at level $n$](../../../../Probability/not-yet-classified/part-17/tree-bh/selected.md) $i$, add the [Benjamini–Hochberg rejections](../../../../Probability/hypothesis-testing/multiple-testing/benjamini-hochberg-procedure/bh-rejections.md) among its [children](../../../../Probability/not-yet-classified/part-17/tree-bh/family.md), using the [working level](../../../../Probability/not-yet-classified/part-17/tree-bh/working-level.md)

$$q^{(n+1)} \prod_{j \in A(i)} \frac{|R_n \cap \mathcal F_j|}{|\mathcal F_j|}.$$

Here $R_n$ is the rejection set through level $n$, $A(i)$ consists of the [strict ancestors](../../../../Probability/not-yet-classified/part-17/tree-bh/ancestors.md) of $i$, and $\mathcal F_j$ is the set of children of $j$. The empty product is one, so the root's children are tested at $q^{(1)}$ if the root is rejected and $L \ge 1$. An empty family adds nothing. If a level has no rejections, no later level adds any either.

## Remarks

The source's claims beyond the statement above. For the error criterion and optional parent $p$-values in Bogomolov et al., sections 2–4.1, equations (1)–(2) (not read; unverified), see the following statements:

- [TreeBH produces hierarchical rejection sets](../../../../Probability/not-yet-classified/part-17/tree-bh/is-hierarchical-tree-bh.md). A probability law on [hierarchical rejection sets](../../../../Probability/not-yet-classified/part-17/tree-bh/is-hierarchical.md) determines the [selective false discovery rate](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-fdr.md) via the [recursive selective error](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-error.md).
- The [one-generation error](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-error-one.md) gives the [level-one FDR identity when the root is rejected almost surely](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-fdr-one.md). The [weighted sum identity](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-error-eq-sum.md) uses [family weights](../../../../Probability/not-yet-classified/part-17/tree-bh/family-weight.md), not the working levels.
- [Simes' rule](../../../../Probability/not-yet-classified/part-17/tree-bh/simes-pvalue.md) is one way to choose parent $p$-values, not a requirement of TreeBH.

## Sources

- M. Bogomolov, C. B. Peterson, Y. Benjamini and C. Sabatti, "Hypotheses on a tree: new error rates and testing strategies", Biometrika 108 (2021), 575–590, <https://doi.org/10.1093/biomet/asaa086> (PMC9945647), sections 2–4.1, Equations (1)–(2) (not read; unverified).
