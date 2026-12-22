# Local embeddings of smooth morphisms

Let $k$ be an infinite field and let $X$, $Y$ and $A_X$ be schemes of finite type over $k$, together
with a [smooth morphism](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
$h \colon Y \to X$, a closed immersion $i \colon X \hookrightarrow A_X$ and a point $y \in Y$. Then $y$
has an open neighbourhood $Y^0$ in $Y$ and $h(y)$ has an open neighbourhood $A_X^0$ in $A_X$, with
$h(Y^0) \subseteq X^0 = X \cap A_X^0$, for which there exist a closed immersion $j$ of $Y^0$ into a
scheme $A_Y^0$ and a smooth morphism $h_A \colon A_Y^0 \to A_X^0$ with $h_A \circ j = i \circ
h|_{Y^0}$, making the square cartesian: the pair $(h|_{Y^0}, j)$ identifies $Y^0$ with $X^0
\times_{A_X^0} A_Y^0$.

Kollár works locally with a general linear projection, which needs $k$ to be infinite; he needs no
other case.

## Depends on

- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for the smooth morphisms $h$ and $h_A$

## Sources

- J. Kollár, "Resolution of singularities – Seattle lecture", arXiv:math/0508332 (version 3),
  <https://arxiv.org/abs/math/0508332v3>: Lemma 41 with its proof (over infinite fields), p. 27.
