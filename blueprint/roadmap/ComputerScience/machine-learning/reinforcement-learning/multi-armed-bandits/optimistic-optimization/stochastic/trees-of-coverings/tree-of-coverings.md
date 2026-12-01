# Tree of coverings

Let $(\mathcal X, \mathcal A)$ be a measurable space. A *tree of coverings* of $\mathcal X$ gives, for every depth
$h \ge 0$ and every index $i$ with $1 \le i \le 2^h$, a measurable set $P_{h,i} \subseteq \mathcal X$, the *region* of
the *node* $(h, i)$, such that

- $P_{0,1} = \mathcal X$;
- $P_{h,i} = P_{h+1, 2i-1} \cup P_{h+1, 2i}$ for every node $(h, i)$.

The nodes $(h + 1, 2i - 1)$ and $(h + 1, 2i)$ are the *children* of $(h, i)$, which is their *parent*, and the node
$(0, 1)$ is the *root*. The regions need not be disjoint, and they may be empty.

The source's condition (2) reads $P_{h,i} = P_{h+1, 2i-1} \cup P_{h, 2i}$, a misprint for the second child
$P_{h+1, 2i}$, which is the relation used here and in its analysis.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, conditions (1) and (2).

## Depends on

- [σ-algebra](../../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
