# Transition operator admitting a low-rank decomposition

Let $S$ be a measurable space of
states, $A$ a type of actions and $d \in \mathbb{N}$, and let $T$ assign to each pair
$(x, a) \in S \times A$ a measure $T(\cdot \mid x, a)$ on $S$. Then $T$ is a transition operator
$S \times A \to \Delta(S)$ that *admits a low-rank decomposition with dimension* $d$ if every
$T(\cdot \mid x, a)$ is a probability measure and there are embeddings
$\phi : S \times A \to \mathbb{R}^d$ and $\mu = (\mu^{(1)}, \dots, \mu^{(d)})$, $d$ signed measures
on $S$, that form a low-rank decomposition of $T$ (`IsLowRankDecomposition`):
$T(B \mid x, a) = \sum_{i=1}^d \phi(x, a)_i \, \mu^{(i)}(B)$ for all $(x, a)$ and every measurable
$B \subseteq S$, $\lVert \phi(x, a) \rVert_2 \le 1$ for all $(x, a)$, and
$\lVert \int_S g \, d\mu \rVert_2 \le \sqrt d$ for every measurable $g : S \to [0, 1]$. Here
$\mathbb{R}^d$ is the Euclidean space indexed by $\{0, \dots, d - 1\}$, and the embeddings are only
asserted to exist.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1.
