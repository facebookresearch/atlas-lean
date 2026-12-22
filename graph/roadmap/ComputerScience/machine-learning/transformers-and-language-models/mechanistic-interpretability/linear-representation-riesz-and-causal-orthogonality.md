# Riesz duality and causal orthogonality of linear concept representations

Under the linear representation hypothesis with a nondegenerate causal inner product, unembedding and embedding concept directions are uniquely identified up to positive scaling via the Riesz isomorphism, and causally separable concepts are mutually orthogonal.

Let $\mathcal{V}$ be a finite vocabulary with softmax next-token model $\Pr(Y = y \mid x) \propto \exp(\langle \lambda(x), \gamma(y) \rangle)$ in $\mathbb{R}^d$ ($d \ge 1$), and suppose $W_1, \dots, W_d$ is a maximal set of $d$ causally separable binary concepts with linearly independent unembedding representations $\bar{\gamma}_{W_1}, \dots, \bar{\gamma}_{W_d} \in \mathbb{R}^d$ and embedding representations $\bar{\lambda}_{W_1}, \dots, \bar{\lambda}_{W_d} \in \mathbb{R}^d$.

Then (Park, Choe, and Veitch, ICML 2024, Lemma 2.4 and Theorems 2.2, 2.5, and 3.2):

1. **Biorthogonality and interventional steering (Lemma 2.4, Theorem 2.5).** For every $i, j \in \{1, \dots, d\}$, $\langle \bar{\lambda}_{W_i}, \bar{\gamma}_{W_j} \rangle = 0$ whenever $i \ne j$ and $\langle \bar{\lambda}_{W_i}, \bar{\gamma}_{W_i} \rangle > 0$; consequently, adding $\alpha \bar{\lambda}_{W_i}$ to $\lambda(x)$ shifts the log-odds of $W_i$ while leaving every causally separable concept $W_j$ ($j \ne i$) invariant.

2. **Riesz unification (Theorem 3.2).** Suppose that for every concept $W$ there are concepts $Z_1, \dots, Z_{d-1}$, each causally separable with $W$, such that $\bar{\gamma}_W, \bar{\gamma}_{Z_1}, \dots, \bar{\gamma}_{Z_{d-1}}$ is a basis of $\mathbb{R}^d$. Then, for every causal inner product $\langle \cdot, \cdot \rangle_C$ and every concept $W$, the image of the unembedding representation $\bar{\gamma}_W$ under the Riesz isomorphism $\bar{\gamma} \mapsto \langle \bar{\gamma}, \cdot \rangle_C$ is the embedding representation of $W$: $\langle \bar{\gamma}_W, \cdot \rangle_C = \bar{\lambda}_W^\top$ (for the canonical representation, $\langle \bar{\gamma}_W, \bar{\gamma}_W \rangle_C = 1$).

## Depends on

- [Linear concept representations and the causal inner product](counterfactual-concept-representation-and-causal-inner-product.md)

## Proof depends on

- [Linear concept representations and the causal inner product](counterfactual-concept-representation-and-causal-inner-product.md)

## Sources

- K. Park, Y. J. Choe, and V. Veitch, *The linear representation hypothesis and the geometry of large language models*, Proceedings of the 41st International Conference on Machine Learning (ICML 2024), PMLR 235, 39643–39666, Lemma 2.4 and Theorems 2.2, 2.5, and 3.2. <https://proceedings.mlr.press/v235/park24c.html>
