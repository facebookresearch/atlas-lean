# The chase for inclusion dependencies

Write an [inclusion dependency](../../dependencies-and-the-chase/ind.md) as $\sigma = R[i_1, \dots, i_m] \subseteq P[j_1, \dots, j_m]$, identifying
the attributes of each relation with its positions. Let $S$ be a finite set of atoms whose terms are constants and variables, and $\Sigma$ a set of inclusion dependencies. Chase sequences require every dependency of $\Sigma$ to have arity $m \ge 1$: if one has arity $0$, $S$ has no chase sequence under $\Sigma$, and so no result of the chase. The chase sequences below start from $S$, and their results may be infinite.

For a tuple $\bar u$ of terms at the positions of $R$, let $\mathrm{new}(\sigma, \bar u)$ be the atom $P(v_1, \dots, v_{\mathrm{ar}(P)})$
with $v_{j_k} = u_{i_k}$ for $k \in [m]$ and, at every other position $\ell$, the fresh variable determined by $\sigma$, $\ell$ and
$(u_{i_1}, \dots, u_{i_m})$ alone. Fresh variables differ from the terms of $S$, and fresh variables for different triples differ.
The dependency $\sigma$ is *applicable* to a set of atoms $X$ with $\bar u$ when $R(\bar u) \in X$ and
$\mathrm{new}(\sigma, \bar u) \notin X$; applying it adds $\mathrm{new}(\sigma, \bar u)$.

A finite chase sequence of $S$ under $\Sigma$ is $S = S_0, \dots, S_n$ where each $S_{i+1}$ is obtained from $S_i$ by applying a
dependency of $\Sigma$ applicable to $S_i$, and none is applicable to $S_n$; its result is $S_n$. An infinite chase sequence
$S = S_0, S_1, \dots$ obtains each $S_{i+1}$ from $S_i$ in the same way and is fair: for every $i$, every $\sigma \in \Sigma$ and every
atom $R(\bar u)$ of $S_i$ on the left-hand relation of $\sigma$, the atom $\mathrm{new}(\sigma, \bar u)$ belongs to some $S_j$ with
$j > i$; its result is $\bigcup_i S_i$. A set of atoms is a *result of the chase* of $S$ under $\Sigma$ when it is the result of
some finite or some infinite chase sequence of $S$ under $\Sigma$.

## Remarks

The source's claims beyond the statement above. For a finite $\Sigma$, the chase of $S$ under $\Sigma$ [has a unique result](the-ind-chase-has-a-unique-result.md), which the source writes $\mathrm{Chase}(S, \Sigma)$ (after Lemma 11.6, p. 81). The chase of $\{R(a, b)\}$ under $R[2] \subseteq R[1]$ is infinite (p. 80): it has [no finite chase sequence](../not-nonempty-finite-chase-sequence.md), and the result of its infinite chase sequence is [an infinite set of atoms](../infinite-result.md).

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 11.2 (pp. 77–78), the chase step and Definition 11.5 (pp. 79–80), the example after Definition 11.5 (p. 80) and the definition of $\mathrm{Chase}(S, \Sigma)$ after Lemma 11.6 (p. 81).
