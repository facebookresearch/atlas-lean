# For a family of bounded linear operators on a normed space with unbounded operator norms, each set where the pointwise supremum exceeds a given level is open and dense

Let $X$ be a normed space over $\mathbb R$ or $\mathbb C$, let $Y$ be a normed space over the same field, and let $\mathcal T$ be a family of bounded linear operators $X\to Y$ whose operator norms $\|T\|$, $T\in\mathcal T$, have no finite upper bound. For a real number $k\ge0$ put

$$
U_k=\Bigl\{x\in X:\ \sup_{T\in\mathcal T}\|Tx\|>k\Bigr\}.
$$

where the supremum is taken in $[0,+\infty]$.

**Lemma.** Each $U_k$ is open and dense in $X$.

The hypothesis forces $\mathcal T$ to be nonempty and $X\neq\{0\}$. Completeness of $X$ is not needed.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)

## Proof depends on

- Each bounded linear operator is continuous (plain text).
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md), for openness of a union of open sets.
- [A set is dense iff it meets every nonempty basis element](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md), with the basis of open balls, for the density test.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
