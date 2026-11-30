# Injective dimension of an object

Let $\mathcal C$ be an abelian category and $X$ an object of $\mathcal C$. Say $X$ has
injective dimension $< n$ if $\operatorname{Ext}^i(Y, X) = 0$ for all objects $Y$ and all
$i \ge n$. The *injective dimension* of $X$ is the infimum, in
$\{-\infty\} \cup \{0, 1, 2, \ldots, \infty\}$, of the $n$ such that $X$ has injective
dimension $< i$ for every integer $i > n$. It is $-\infty$ exactly when $X$ is zero and $0$ for a
nonzero injective object.

For modules over a ring this is the least length of an injective resolution;
[Baer's criterion](../../../Algebra/modules/baer-criterion.md) recognizes the injective modules.

## Sources

- The Stacks Project, Section 15.71 (Injective dimension), Definition 15.71.1 and Lemma 15.71.2,
  <https://stacks.math.columbia.edu/tag/0A5R>.
