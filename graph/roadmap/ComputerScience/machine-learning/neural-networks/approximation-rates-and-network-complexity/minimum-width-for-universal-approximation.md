# Minimum width for universal approximation by deep ReLU networks

Deep ReLU networks of arbitrary depth are dense in $L^p$ exactly when their width reaches $\max(d_x + 1, d_y)$. For scalar outputs in $L^1$ this sharpens the earlier sufficient width $d_x + 4$.

**Theorem (minimum width for $L^p$ universal approximation).** Let $d_x, d_y \ge 1$ and $1 \le p < \infty$. For $w \ge 1$, let $\mathcal{N}_w$ be the set of maps $\mathbb{R}^{d_x} \to \mathbb{R}^{d_y}$ computed by feedforward networks of any finite depth with affine layers and coordinatewise ReLU activation $\sigma(t) = \max(t, 0)$ on every hidden layer, all of whose hidden layers have width at most $w$. Then $\mathcal{N}_w \cap L^p(\mathbb{R}^{d_x}, \mathbb{R}^{d_y})$ is dense in $L^p(\mathbb{R}^{d_x}, \mathbb{R}^{d_y})$ (networks computing maps outside $L^p$, such as nonzero constants, are not counted), that is, for every $f \in L^p(\mathbb{R}^{d_x}, \mathbb{R}^{d_y})$ and $\varepsilon > 0$ there is $N \in \mathcal{N}_w$ with

$$
\Bigl( \int_{\mathbb{R}^{d_x}} \| f(x) - N(x) \|^p \, dx \Bigr)^{1/p} < \varepsilon,
$$

if and only if $w \ge \max(d_x + 1, d_y)$.

## Expansion

Sufficiency proceeds through an encoder–memorizer–decoder construction: an encoder of width $d_x + 1$ quantizes the input into a single real code, a memorizer maps codes to codes for a step-function approximation of the target, and a decoder of width $d_y$ unpacks the output code. Necessity uses that a network of width at most $d_x$ has a nontrivial affine hyperplane on whose preimage regions the function cannot vary enough, and an output-width argument for $d_y$. Pages needed: the $L^p$ step-function approximation lemma, the width-$(d_x+1)$ encoder construction, the coding/decoding lemmas, and the two lower-bound constructions.

## Depends on

- [Width-bounded universal approximation for deep ReLU networks](../depth-separation-and-multivariate-expressivity/width-bounded-relu-universal-approximation.md)

## Proof depends on

- [Width-bounded universal approximation for deep ReLU networks](../depth-separation-and-multivariate-expressivity/width-bounded-relu-universal-approximation.md)

## Sources

- S. Park, C. Yun, J. Lee and J. Shin, *Minimum width for universal approximation*, International Conference on Learning Representations (ICLR 2021), 2021; numbering of arXiv:2006.08859v1, Theorem 1. <https://arxiv.org/abs/2006.08859v1>
