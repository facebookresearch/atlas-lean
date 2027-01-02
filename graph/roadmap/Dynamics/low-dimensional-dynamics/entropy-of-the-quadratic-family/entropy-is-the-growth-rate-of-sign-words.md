# The entropy of a quadratic map is the growth rate of its sign words

Let $0<a\le2$ and $Q_a(x)=1-ax^2$ on $[-1,1]$. For $n\ge1$ let $N_n(a)$ be the set of the words of length $n$ in the letters $L$ and $R$ that are the [word](kneading-words-are-monotone-in-the-parameter.md) $I_{a,n}(x)$ of some $x\in[-1,1]$: the letters say whether $x,Q_a(x),\dots,Q_a^{n-1}(x)$ are negative or positive, and none of these numbers is $0$. Let $p_n(a)$ be the number of the words in $N_n(a)$. Then

$$
h_{\mathrm{top}}(Q_a)=\lim_{n\to\infty}\frac1n\log p_n(a)=\inf_{n\ge1}\frac1n\log p_n(a).
$$

## Depends on

- [Topological entropy of a self-map of a compact space](../../topological-symbolic-dynamics/topological-entropy/topological-entropy.md)
- [Kneading words of the quadratic family are monotone in the parameter](kneading-words-are-monotone-in-the-parameter.md), for the words

## Proof depends on

- [Topological entropy does not depend on the compatible uniformity](../../topological-symbolic-dynamics/topological-entropy/cover-entropy-eq-topological-entropy.md), for the entropy as the cover entropy of the uniformity of the metric of $[-1,1]$; the metric entourages $|x-y|<\varepsilon$ suffice to compute it
- [The normalised limit of a subadditive sequence](../../../Analysis/sequences-and-series/convergence/real-sequences-and-subsequences/fekete-s-subadditive-lemma/the-normalised-limit-of-a-subadditive-sequence.md)
- [Kneading words of the quadratic family are monotone in the parameter](kneading-words-are-monotone-in-the-parameter.md), item 1

## Expansion

Compare the statement with the theorem on numbers of laps in the cited article.

## Sources

- M. Misiurewicz and W. Szlenk, *Entropy of piecewise monotone mappings*, Studia Mathematica 67 (1980), 45–63 (not read; unverified): background, for the entropy as a growth rate of numbers of laps.
The statement in this form and its proof are derived here.
