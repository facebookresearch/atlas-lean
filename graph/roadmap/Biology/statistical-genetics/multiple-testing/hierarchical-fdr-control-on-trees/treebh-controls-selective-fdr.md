# TreeBH controls the selective false discovery rate at every level

Use the setting and notation of [the selective false discovery rate and TreeBH](selective-fdr-and-the-treebh-procedure.md), which runs the [Benjamini–Hochberg procedure](../../../../Probability/hypothesis-testing/multiple-testing/benjamini-hochberg-procedure/bh-rejections.md) in each selected family. Assume all $p$-values lie in $[0, 1]$ and those of true null hypotheses at level $L$ are [valid](../../../../Probability/hypothesis-testing/multiple-testing/valid-p-values-and-false-discovery-proportion/is-valid-pvalue.md) ($\Pr(P_i \le t) \le t$ for all $t \in [0, 1]$), and consider the assumptions:

- (A1) the vector of $p$-values at the finest level $L$ is positive regression dependent on the subset of true null hypotheses;
- (A3) each parent $p$-value is $P_i = f_i(P_{\mathcal{F}_i})$ for a coordinatewise nondecreasing combination function $f_i : [0, 1]^{|\mathcal{F}_i|} \to [0, 1]$ of the $p$-values of the family it indexes;
- (A4) each hypothesis at level $\ell \le L - 1$ is the intersection of its children.

A hierarchical procedure is **consonant** if whenever a parent hypothesis is rejected, at least one hypothesis in the family it indexes is rejected.

**Statement.**

1. For a consonant hierarchical testing procedure, $\mathrm{sFDR}_{\ell-1} \le \mathrm{sFDR}_\ell$ for every $\ell \ge 1$, with equality under (A4) when every level-$\ell$ family consists entirely of true nulls or entirely of false nulls (the source's Proposition 1(i) states this equality case without explicitly assuming (A4), which is needed so that a false parent cannot have only true-null children).
2. If the root is tested at level $q^{(0)}$ (proceeding to step 1 only if the root is rejected), parent $p$-values are computed by Simes' rule from their children, and $q^{(0)} \le q^{(1)} \le \dots \le q^{(L)}$, TreeBH is consonant.
3. Under (A1) and (A3) with $q^{(L)} \ge 0$, TreeBH guarantees $\mathrm{sFDR}_L \le q^{(L)}$.
4. Under (A1), (A4) and (A3) with Simes' rule, the root tested at level $q^{(0)}$, and equal targets $q^{(0)} = \dots = q^{(L)} = q \in [0, 1]$, TreeBH guarantees $\mathrm{sFDR}_\ell \le q$ for every $\ell \in \{0, \dots, L\}$; the bound is attained when all nulls are true with independent uniform $p$-values.

## Depends on

- [TreeBH procedure](selective-fdr-and-the-treebh-procedure.md)
- [Hypothesis tree](../../../../Probability/not-yet-classified/part-17/tree-bh/hypothesis-tree.md)
- [Family of children](../../../../Probability/not-yet-classified/part-17/tree-bh/family.md)
- [Hierarchical rejection set](../../../../Probability/not-yet-classified/part-17/tree-bh/is-hierarchical.md)
- [Selective error](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-error.md)
- [Selective false discovery rate](../../../../Probability/not-yet-classified/part-17/tree-bh/selective-fdr.md)
- [Simes parent p-value](../../../../Probability/not-yet-classified/part-17/tree-bh/simes-pvalue.md)
- [Strict ancestors](../../../../Probability/not-yet-classified/part-17/tree-bh/ancestors.md)
- [Selected hypotheses at a level](../../../../Probability/not-yet-classified/part-17/tree-bh/selected.md)
- [TreeBH working level](../../../../Probability/not-yet-classified/part-17/tree-bh/working-level.md)
- [Positive regression dependence on a subset](../../../../Probability/hypothesis-testing/multiple-testing/benjamini-hochberg-procedure/is-prdson.md)
- [Benjamini–Hochberg rejection set](../../../../Probability/hypothesis-testing/multiple-testing/benjamini-hochberg-procedure/bh-rejections.md)
- [Valid p-value](../../../../Probability/hypothesis-testing/multiple-testing/valid-p-values-and-false-discovery-proportion/is-valid-pvalue.md)

## Expansion

Part 4 follows from parts 1–3: part 3 bounds the finest level, part 2 gives consonance, and part 1 propagates the bound to coarser levels. Consonance makes the error of a rejected parent an average over a nonempty set of rejected children, so the level-$(\ell-1)$ error indicator is dominated by the averaged level-$\ell$ errors. The paper also proves a generalized version in which each selected family is tested by any simple selection rule controlling an error rate $\mathbb{E}(\mathcal{C}_i)$, under independence across finest-level families.

## Sources

- M. Bogomolov, C. B. Peterson, Y. Benjamini and C. Sabatti, "Hypotheses on a tree: new error rates and testing strategies", Biometrika 108 (2021), 575–590, <https://doi.org/10.1093/biomet/asaa086> (PMC9945647), section 4.2, Definition 1, Assumptions 1–4, Proposition 1, Lemma 1, Theorem 1 and Remark 2 (not read; unverified).
