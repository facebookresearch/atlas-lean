# Lloyd assignments stabilize under strict descent

Let $x_1,\ldots,x_n\in\mathbb R^d$, with $n,d,k$ positive integers. Repeated
observations, $k=1$ and $k\ge n$ are allowed. Start with arbitrary centres
$c_0(j)\in\mathbb R^d$ for $0\le j<k$. At each $t\in\mathbb N$ choose a label
$a_t(i)$ minimizing $\lVert x_i-c_t(j)\rVert$ over $j$ for each $1\le i\le n$.
For each occupied label $j$, let $c_{t+1}(j)$ be the centroid of the observations
with $a_t(i)=j$. This statement allows any $c_{t+1}(j)\in\mathbb R^d$ for an
empty label, subject to the descent hypothesis below.

Measure the cost **after** this update:

$$
Q_t=\sum_{i=1}^n\lVert x_i-c_{t+1}(a_t(i))\rVert^2.
$$

Suppose the conventions for ties and empty clusters satisfy the following
condition at every step:

$$
a_{t+1}\ne a_t\quad\Longrightarrow\quad Q_{t+1}<Q_t.
$$

Then there is a $T\in\mathbb N$ such that $a_t=a_T$ for all $t\ge T$.
The strict inequality is a hypothesis, not a consequence asserted here for
every deterministic tie rule.

## Depends on

- [Nearest-center assignment](k-means-clustering/nearest.md)
- [Centroid](k-means-clustering/centroid.md)
- [The k-means cost](k-means-clustering/cost.md)

## Proof depends on

- [Centers of empty clusters do not affect the k-means cost](k-means-clustering/cost-congr-centers.md)

## Sources

- B. Manthey and J. van Rhijn, [*Worst-Case and Smoothed Analysis of the Hartigan–Wong Method for k-Means Clustering*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol289-stacs2024/LIPIcs.STACS.2024.52/LIPIcs.STACS.2024.52.pdf),
  STACS 2024, §1, pp. 52:1–52:2: the argument for Lloyd's method from strict
  decrease and finitely many assignments. The passage does not prescribe how to
  resolve ties or handle empty clusters.
- D. J. C. MacKay, [*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
  Cambridge University Press, fourth printing, version 7.2 (2005), §20.1,
  pp. 285–286 (not read; unverified): indexed observations and the update on occupied clusters.
