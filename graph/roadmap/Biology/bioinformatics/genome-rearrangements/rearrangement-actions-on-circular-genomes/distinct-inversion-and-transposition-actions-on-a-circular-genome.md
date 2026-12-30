# Distinct inversion and transposition actions on a circular genome

**Setting.** Let $n \ge 1$ be the number of oriented regions. As in [the count of $k$-cut rearrangements](number-of-k-cut-rearrangements-of-a-circular-genome.md), a signed circular genome is a coset $\mathcal D_n\sigma$, where $\sigma$ belongs to the group $H_n$ of signed permutations of the positions and $\mathcal D_n$ consists of the rotations and flips of the circle. Number the positions modulo $n$. The [signed successor](next-pos.md) $s$ sends $i$ to $i+1$ and its inverted copy $\bar i$ to $\overline{i-1}$. For $\alpha \in H_n$, the [cut set](cuts.md) $\mathrm{cuts}(\alpha)$ consists of the junctions $i$ with $\alpha(s(i))\ne s(\alpha(i))$.

Allowing for symmetries of both the genome and the reference circle gives the [action](rearrangement-action.md) $A(\alpha)=\mathcal D_n\alpha\mathcal D_n$. In the group algebra $\mathbb C[H_n]$, let

$$\mathbf z = \frac{1}{2n}\sum_{d \in \mathcal D_n} d.$$

**Proposition.** For all $\alpha,\beta \in H_n$,

$$\mathbf z\alpha\mathbf z = \mathbf z\beta\mathbf z \quad\Longleftrightarrow\quad A(\alpha)=A(\beta).$$

When these elements of the group algebra agree, $\mathrm{cuts}(\beta)$ is the image of $\mathrm{cuts}(\alpha)$ under $i\mapsto i+c$ or $i\mapsto c-i$ for some $c$ modulo $n$. Thus the [cut count](cut-count.md) of an action is well defined by $k(A(\alpha))=|\mathrm{cuts}(\alpha)|$.

1. $k(A(\alpha))=2$ exactly when $\alpha$ is a [signed inversion](is-signed-inversion.md): up to left multiplication by $\mathcal D_n$, it reverses a nonempty proper segment and flips its orientations. There are $\lfloor n/2 \rfloor$ distinct such actions.
2. $k(A(\alpha))=3$ exactly when $\alpha$ is a [signed transposition](is-signed-transposition.md): up to the same symmetry, it exchanges two adjacent nonempty segments, inverting at most one and leaving at least one region outside them. There are $\lfloor n^2/3 \rfloor - \lfloor n/2 \rfloor$ distinct such actions.

Here $\lfloor n/2 \rfloor \le \lfloor n^2/3 \rfloor$. Both counts vanish for $n=1$, and the second also vanishes for $n=2$.

## Proof sketch

Up to rotation and reflection, two cuts are determined by the length of the shorter arc between them, which takes $\lfloor n/2 \rfloor$ values, and there is only one non-trivial way to rejoin two segments. Three cuts split the circle into three segments whose sizes form a partition of $n$ into three parts. Reassembling three unlabelled segments without restoring an adjacency gives $2$ distinct actions if all parts are equal, $3$ if exactly two are equal and $4$ if all differ; there are $\lfloor (n-1)/2 \rfloor$ partitions with at least two equal parts: when $3 \mid n$ one of them has all three parts equal and the other $\lfloor (n-1)/2 \rfloor - 1$ have exactly two equal parts, and when $3 \nmid n$ all $\lfloor (n-1)/2 \rfloor$ have exactly two equal parts. Summing over the partitions of $n$ into three parts with these weights gives $\lfloor n^2/3 \rfloor - \lfloor n/2 \rfloor$. These counts fix the number of distinct event types in a model-based (likelihood) distance for circular genomes when one restricts to inversions and transpositions.

## Sources

- Joshua Stevenson, Venta Terauds and Jeremy Sumner, "Rearrangement Events on Circular Genomes", *Bulletin of Mathematical Biology* 85 (2023), 107, <https://doi.org/10.1007/s11538-023-01209-5>. Preprint version: arXiv:2202.01968 (2022), Section 4.2 ("How many distinct $k$-cut rearrangement actions are there?"): the propositions counting 2-cut and 3-cut actions and the two counting lemmas on reassembling three segments and on partitions into three parts, <https://doi.org/10.48550/arXiv.2202.01968>.
