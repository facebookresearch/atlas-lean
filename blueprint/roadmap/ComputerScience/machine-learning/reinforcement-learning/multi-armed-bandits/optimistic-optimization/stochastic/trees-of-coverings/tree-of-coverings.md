# Tree of coverings

Let $(\mathcal X, \mathcal A)$ be a measurable space. A *tree of coverings* of $\mathcal X$ gives, for every depth
$h \ge 0$ and every index $i$ with $1 \le i \le 2^h$, a measurable set $P_{h,i} \subseteq \mathcal X$, the *region* of
the *node* $(h, i)$, such that

- $P_{0,1} = \mathcal X$;
- $P_{h,i} = P_{h+1, 2i-1} \cup P_{h+1, 2i}$ for every node $(h, i)$.

The nodes $(h + 1, 2i - 1)$ and $(h + 1, 2i)$ are the *children* of $(h, i)$, which is their *parent*, and the node
$(0, 1)$ is the *root*. The regions need not be disjoint, and they may be empty.

In the formal statement, indices are counted from $0$: the node $(h, i)$ of this page, $1 \le i \le 2^h$, is the node
$(h, i - 1)$ there, whose index ranges over $0, \dots, 2^h - 1$. So the root is $(0, 0)$ there, and the children of a
node $(h, i)$ there are $(h + 1, 2i)$ and $(h + 1, 2i + 1)$.

The source's condition (2) reads $P_{h,i} = P_{h+1, 2i-1} \cup P_{h, 2i}$, a misprint for the second child
$P_{h+1, 2i}$, which is the relation used here and in its analysis.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, conditions (1) and (2).
