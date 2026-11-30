# Projective dimension of an object

Let $\mathcal C$ be an abelian category and $X$ an object of $\mathcal C$. Say $X$ has
projective dimension $< n$ if $\operatorname{Ext}^i(X, Y) = 0$ for all objects $Y$ and all
$i \ge n$. The *projective dimension* of $X$ is the infimum, in
$\{-\infty\} \cup \{0, 1, 2, \ldots, \infty\}$, of the $n$ such that $X$ has projective
dimension $< i$ for every integer $i > n$. It is $-\infty$ exactly when $X$ is zero, $0$ for a
nonzero projective object, and $\infty$ when no bound exists.

For the category of modules over a ring $R$ this is the projective dimension
$\operatorname{pd}_R M$, the least length of a projective resolution of $M$.

## Sources

- The Stacks Project, Section 10.109 (Rings of finite global dimension), Definition 10.109.2 and
  Lemma 10.109.8, <https://stacks.math.columbia.edu/tag/00O2>.
