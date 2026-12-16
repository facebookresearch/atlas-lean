# Local embeddings of smooth morphisms

Let $k$ be an infinite field, $X$, $Y$ and $A_X$ schemes of finite type over $k$, $h \colon Y \to X$
a [smooth morphism](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
$y \in Y$ a point and $i \colon X \hookrightarrow A_X$ a closed immersion. Then there are an open
neighbourhood $Y^0$ of $y$ in $Y$, an open neighbourhood $A_X^0$ of $h(y)$ in $A_X$, with $X^0 = X
\cap A_X^0$ and $h(Y^0) \subseteq X^0$, a smooth morphism $h_A \colon A_Y^0 \to A_X^0$ and a closed
immersion $j \colon Y^0 \hookrightarrow A_Y^0$ such that $h_A \circ j = i \circ h|_{Y^0}$ and the
resulting square is cartesian: the pair $(h|_{Y^0}, j)$ identifies $Y^0$ with $X^0 \times_{A_X^0}
A_Y^0$.

Kollár works locally with a general linear projection, which needs $k$ to be infinite; he needs no
other case.

## Depends on

- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for the smooth morphisms $h$ and $h_A$

## Sources

- J. Kollár, "Resolution of singularities – Seattle lecture", arXiv:math/0508332 (version 3),
  <https://arxiv.org/abs/math/0508332v3>: Lemma 41 with its proof (over infinite fields), p. 27.
