# ε-net of a range space

A *range space* is a pair $(X, R)$ of a set $X$, the *ground set*, and a family $R$ of subsets of $X$, the *ranges*; $X$ and $R$ may be infinite.

For a finite set $x$ and a real number $\varepsilon$, a finite multiset $N$ is an *$\varepsilon$-net* for $x$ if $x$ is nonempty and contained in $X$, $0 \le \varepsilon \le 1$, every point of $N$ lies in $x$, and every range $r \in R$ with $m(r) \ge \varepsilon$ contains a point of $N$, where $m(r) = |r \cap x| / |x|$ is the *measure* of $r$. An ordinary subset of $x$ is the multiset without repetitions, and repetitions do not affect whether a range contains a point of $N$.

## Remarks

The source's claims beyond the statement above. Har-Peled defines projections, shattering and the VC dimension: "Let $\mathsf S = (\mathsf X, \mathcal R)$ be a range space. For $Y \subseteq \mathsf X$, let $\mathcal R_{|Y} = \{ \mathbf r \cap Y \mid \mathbf r \in \mathcal R \}$ denote the projection of $\mathcal R$ on $Y$. The range space $\mathsf S$ projected to $Y$ is $\mathsf S_{|Y} = (Y, \mathcal R_{|Y})$. If $\mathcal R_{|Y}$ contains all subsets of $Y$ (i.e., if $Y$ is finite, we have $|\mathcal R_{|Y}| = 2^{|Y|}$), then $Y$ is shattered by $\mathcal R$ (or equivalently $Y$ is shattered by $\mathsf S$). The Vapnik-Chervonenkis dimension (or VC dimension) of $\mathsf S$, denoted by $\dim_{\mathsf{VC}}(\mathsf S)$, is the maximum cardinality of a shattered subset of $\mathsf X$. If there are arbitrarily large shattered subsets, then $\dim_{\mathsf{VC}}(\mathsf S) = \infty$." (Definition 7.1.4). He defines $\varepsilon$-samples: "Let $\mathsf S = (\mathsf X, \mathcal R)$ be a range space, and let $\mathsf x$ be a finite subset of $\mathsf X$. For $0 \le \varepsilon \le 1$, a subset $C \subseteq \mathsf x$ is an $\varepsilon$-sample for $\mathsf x$ if for any range $\mathbf r \in \mathcal R$, we have $\left| \overline{m}(\mathbf r) - \overline{s}(\mathbf r) \right| \le \varepsilon$, where $\overline{m}(\mathbf r) = |\mathsf x \cap \mathbf r| / |\mathsf x|$ is the measure of $\mathbf r$ (see Definition 7.1.2) and $\overline{s}(\mathbf r) = |C \cap \mathbf r| / |C|$ is the estimate of $\mathbf r$ (see Definition 7.1.3). (Here $C$ might be a multi-set, and as such $|C \cap \mathbf r|$ is counted with multiplicity.)" (Definition 7.3.1).

## Related topics

- [Epsilon-net of a sample for a class of events](../../machine-learning/pac-learning/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-of-a-sample.md): the corresponding notion for a class of events under a probability measure.

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "On complexity, sampling, ε-nets and ε-samples" (Chapter 7), <https://sarielhp.org/book/chapters/vc_dim.pdf>: Definitions 7.1.1, 7.1.2 and 7.1.4 (range spaces, measure, shattering and VC dimension), Definition 7.3.1 (ε-sample) and Definition 7.3.3 (ε-net)
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 36, "Range Spaces" and the definition of VC-dimension
