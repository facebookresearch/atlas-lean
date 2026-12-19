# Refined incompatibility and the pairwise homoplasy index

Let an alignment have $N \ge 1$ sampled sequences and $m$ sites with character states $\chi_i$, of which $n \ge 2$ are [parsimony-informative](informative-sites.md) (sites at which two distinct states each occur in at least two sequences), and let $|\chi_i|$ be the [number of distinct states](observed-state-count.md) at site $i$. For two sites $i, j$ let $l(\chi_i, \chi_j)$ be their joint maximum-parsimony score: the least [total number of mutations](joint-mutation-totals.md) that explains both sites on one rooted binary tree whose leaves are the sampled sequences, each once, with unit costs, the mutation counts of the two sites being added. Then $l(\chi_i, \chi_j) \ge (|\chi_i| - 1) + (|\chi_j| - 1)$, and the **[refined incompatibility score](refined-incompatibility.md)**

$$\iota(\chi_i, \chi_j) = l(\chi_i, \chi_j) - (|\chi_i| - 1) - (|\chi_j| - 1)$$

is nonnegative. It vanishes exactly when the two sites are [compatible](joint-compatible.md), and it is the [minimum number of homoplasies](joint-homoplasy-totals.md) among the histories of the two sites without recombination. When the states of both sites lie in one set of two distinct states, $\iota(\chi_i, \chi_j) = 0$ also holds exactly when the two sites do not show all four gametes in the sense of the [four-gamete condition](../../../../coalescent-theory/hudson-kaplan-bound-on-recombination-events/four-gametes.md).

Restrict to the $n$ informative sites, in alignment order, and let $M = (M_{ij})$ be the $n \times n$ [refined incompatibility matrix](incompatibility-matrix.md), $M_{ij} = \iota(\chi_i, \chi_j)$. For a window width $w$ (in bases) and the proportion $q = n/m$ of informative sites, take the [integer window](integer-window.md) $k = \min\{\max\{\lfloor wq \rfloor, 1\},\ n - 1\}$. Then $1 \le k < n$, the number of [pairs](window-pairs.md) $i < j$ of informative sites with $j - i \le k$ is $\sum_{d=1}^{k}(n - d) = k(2n-k-1)/2$, and the **[pairwise homoplasy index](pairwise-homoplasy-index.md)** is the mean score over these pairs:

$$\Phi_w = \frac{2}{k(2n - k - 1)} \sum_{\substack{1 \le i < j \le n\\ j - i \le k}} M_{ij}.$$

## Sources

- T. C. Bruen, H. Philippe, D. Bryant, "A Simple and Robust Statistical Test for Detecting the Presence of Recombination", Genetics 172 (2006), 2665–2681, <https://doi.org/10.1534/genetics.105.048975> (PMC1456386), Methods: "Compatibility and incompatibility" for the joint score, its bound, the refined incompatibility score, compatibility, the minimum number of homoplasies (credited there to Penny and Hendy 1986), the four-gamete test (credited there to Le Quesne 1969), the informative sites and the matrix; "Test statistic ($\Phi_w$)" for $k = wq$ and $\Phi_w$ with its normalizing factor $k(2n - k - 1)/2$. The source's $k = wq$ need not be an integer; the integer window is introduced here, and the bounds $1 \le k < n$ and the count of the pairs are derived here.
