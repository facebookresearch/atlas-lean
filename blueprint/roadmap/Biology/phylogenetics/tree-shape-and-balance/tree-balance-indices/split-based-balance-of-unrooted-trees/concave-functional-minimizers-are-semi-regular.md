# Concave functional minimizers are semi-regular

This page considers split-size functionals $\Phi_f$ on binary unrooted phylogenetic trees whose weight $f$ grows with split size but ever more slowly. It asks what shape the trees with the smallest value of $\Phi_f$ must have.

**Setting.** Let $n \ge 6$, let $X = \{1,\ldots,n\}$ and let $\mathcal T_n^2$ be the set of binary unrooted phylogenetic trees on $X$. These are connected acyclic graphs whose leaves are labelled by $X$ and whose vertices all have degree 3 or 1. For $\tau \in \mathcal T_n^2$ let $\Sigma^*(\tau)$ be its non-trivial splits $A|B$. These are the bipartitions of $X$ induced by inner edges, with $|A|,|B| \ge 2$. The size of a split is $\lVert A|B \rVert = \min(|A|,|B|)$. Let $\mathbb{R}_+$ be the set of non-negative real numbers. For $f : \{2,\ldots,\lfloor n/2 \rfloor\} \to \mathbb{R}_+$ define

$$\Phi_f(\tau) = \sum_{\sigma \in \Sigma^*(\tau)} f(\lVert \sigma \rVert).$$

The function $f$ is strictly increasing if $f(k) < f(k')$ whenever $k < k'$. It is strictly concave on $\{2,\ldots,\lfloor n/2 \rfloor\}$ if $f(k-1) + f(k+1) < 2f(k)$ for every $k$ with $3 \le k \le \lfloor n/2 \rfloor - 1$. A minimizer of $\Phi_f$ over $\mathcal T_n^2$ is a tree $\tau \in \mathcal T_n^2$ with $\Phi_f(\tau) \le \Phi_f(\tau')$ for all $\tau' \in \mathcal T_n^2$.

Take any path $v_1,\dots,v_{k+2}$ of inner vertices of a binary tree $\tau$. It gives a representation of $\tau$ in which two subtrees $X_1,X_2$ hang at $v_1$, two subtrees $X_3,X_4$ hang at $v_{k+2}$, and one subtree $Y_i$ hangs at each interior vertex $v_{i+1}$. Write $x_i=|X_i|$ for the leaf counts, and order them so that $x_1\le x_2$ and $x_3\le x_4$. A binary tree is **semi-regular** if every such representation also has $x_2\le x_3$ or $x_4\le x_1$.

**Theorem.** If $f$ is strictly increasing, strictly concave on $\{2,\ldots,\lfloor n/2 \rfloor\}$ and satisfies $f(3) < 2f(2)$, every minimizer of $\Phi_f$ over $\mathcal T_n^2$ is semi-regular.

The condition $f(3) < 2f(2)$ takes the place of strict concavity at $k = 2$. That case would involve a value $f(1) \ge 0$, but $\Phi_f$ does not use $f(1)$.

## Expansion

Minimizers are not unique in general. Take the split size sequences, which are the sorted sizes of the non-trivial splits. For $n=8$ the sequences $(2,2,2,2,4)$ and $(2,2,2,3,3)$ are incomparable Pareto minima, and $n=12$ already has three.

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Section 4, Theorem 4, <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.
