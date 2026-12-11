# Low-rank decomposition of a transition operator with given embeddings

Let $S$ be a
measurable space of states, $A$ a type of actions and $\iota$ a finite type with $d$ elements, and
let $T$ assign to each pair $(x, a) \in S \times A$ a measure $T(\cdot \mid x, a)$ on $S$. Two
embeddings, $\phi : S \times A \to \mathbb{R}^d$, into the Euclidean space $\mathbb{R}^\iota$, and
$\mu = (\mu^{(i)})_{i \in \iota}$, a vector of $d$ signed measures on $S$, form a *low-rank
decomposition* of $T$ if

$$
T(B \mid x, a) = \langle \phi(x, a), \mu(B) \rangle
  = \sum_{i \in \iota} \phi(x, a)_i \, \mu^{(i)}(B)
$$

for all $(x, a)$ and every measurable $B \subseteq S$, where $T(B \mid x, a)$ is the real value of
the measure ($0$ if it is infinite), under the normalization $\lVert \phi(x, a) \rVert_2 \le 1$ for
all $(x, a)$ and the integrated normalization $\lVert \int_S g \, d\mu \rVert_2 \le \sqrt d$ for
every measurable $g : S \to [0, 1]$ (`IntegratedNormalization`).

The source writes the factorization for densities, $T(x' \mid x, a) =
\langle \phi^\star(x, a), \mu^\star(x') \rangle$, and the normalization with
$\int \mu^\star(x) g(x) \, dx$; here the second embedding is the vector of signed measures
$\mu^{(i)}(B) = \int_B \mu^\star(x')_i \, dx'$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1.
