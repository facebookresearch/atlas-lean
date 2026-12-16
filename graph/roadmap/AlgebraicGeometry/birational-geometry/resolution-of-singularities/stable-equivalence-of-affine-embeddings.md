# Stable equivalence of closed embeddings of an affine scheme

Let $k$ be a field and let $X$ be an affine scheme over $k$ with closed immersions $i_1 \colon X
\hookrightarrow \mathbb{A}^n$ and $i_2 \colon X \hookrightarrow \mathbb{A}^m$ into affine spaces over
$k$. Write
$\mathbb{A}^{n+m} = \mathbb{A}^n \times \mathbb{A}^m$, and let $i_1' = (i_1, 0)$ and $i_2' = (0,
i_2)$ be the closed immersions of $X$ into the two coordinate subspaces of $\mathbb{A}^{n+m}$. Then
some automorphism $\varphi$ of the scheme $\mathbb{A}^{n+m}$, in general not linear, satisfies
$\varphi \circ i_1' = i_2'$.

Choose morphisms $j_1 \colon \mathbb{A}^m \to \mathbb{A}^n$ and $j_2 \colon \mathbb{A}^n \to
\mathbb{A}^m$ with $j_1 \circ i_2 = i_1$ and $j_2 \circ i_1 = i_2$, and compose the automorphisms
$(x, y) \mapsto (x, y + j_2(x))$ and $(x, y) \mapsto (x - j_1(y), y)$.

## Sources

- J. Kollár, "Resolution of singularities – Seattle lecture", arXiv:math/0508332 (version 3),
  <https://arxiv.org/abs/math/0508332v3>: Lemma 39 with its proof, p. 27.
