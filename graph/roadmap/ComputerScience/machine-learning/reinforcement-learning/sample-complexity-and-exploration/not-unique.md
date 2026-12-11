# Low-rank decompositions are not unique

Let $S$ be a measurable space of states, $A$ a type
of actions and $\iota$ a finite type, and let $(\phi, \mu)$, with
$\phi : S \times A \to \mathbb{R}^\iota$ and $\mu = (\mu^{(i)})_{i \in \iota}$ signed measures on
$S$, be a low-rank decomposition of a map $T$ that assigns to each pair $(x, a)$ a measure
$T(\cdot \mid x, a)$ on $S$ (`IsLowRankDecomposition`). Then:

1. for every linear isometry $U$ of $\mathbb{R}^\iota$ onto itself, an orthogonal map,
   $(U \circ \phi, U\mu)$ is a low-rank decomposition of $T$, where $U\mu$ are the signed measures
   $(U\mu)^{(i)} = \sum_j (U e_j)_i \, \mu^{(j)}$, for the standard basis vectors $e_j$, so that
   $(U\mu)(B) = U(\mu(B))$ for every set $B$ (`SignedMeasure.mapVector`,
   `SignedMeasure.mapVector_apply`);
2. in particular $(-\phi, -\mu)$, given by the orthogonal map $U = -1$
   (`SignedMeasure.mapVector_neg_id`), is a low-rank decomposition of $T$;
3. if $T(\cdot \mid x, a)$ is a probability measure for some pair $(x, a)$, then $-\phi \ne \phi$
   and $-\mu \ne \mu$, so $T$ has a second low-rank decomposition of the same dimension, with both
   embeddings changed.

Proof idea: $\langle U\phi(x, a), U\mu(B) \rangle = \langle \phi(x, a), \mu(B) \rangle$, $U$ keeps
the norm of $\phi(x, a)$, and the vector of integrals of $g$ against $U\mu$ is $U$ applied to that
against $\mu$. If $T(\cdot \mid x, a)$ is a probability measure, then
$\sum_i \phi(x, a)_i \, \mu^{(i)}(S) = 1$, so neither $\phi(x, a)$ nor $\mu$ is zero.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1, whose embeddings are only asserted to exist; the source does not state this result.
