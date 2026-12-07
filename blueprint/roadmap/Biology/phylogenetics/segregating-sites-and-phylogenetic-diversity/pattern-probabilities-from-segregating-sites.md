# Pattern probabilities from segregating sites

This page concerns bi-allelic sites on a finite set of taxa. It asks how the symmetrized site-pattern probabilities can be recovered from the probabilities that a site segregates, that is, is not constant, over each subset of taxa.

Let $X$ be a finite set of taxa and consider bi-allelic sites with states $0,1$. For $A \subseteq X$ let $p_A$ be the probability that a site has state 1 exactly on $A$ (any probabilities with $\sum_A p_A = 1$), and $\tilde p_A = (p_A + p_{X \setminus A})/2$. A site **segregates** over $A$ if it is not constant on $A$, so the probability of segregation over $A$ is

$$
s_A = \sum_{B \in \mathcal{S}_A} \tilde p_B, \qquad \mathcal{S}_A = \{B \subseteq X : B \cap A \neq \emptyset,\ A \setminus B \neq \emptyset\},
$$

with $s_A = 0$ when $|A| \le 1$.

**Theorem.** The symmetrized pattern probabilities are recovered by Möbius-type inversion: for all nonempty $B \subsetneq X$, with the sum over all $A \subseteq X$ containing $B$,

$$
\tilde p_B = \frac{1}{2}\sum_{A \supseteq B} (-1)^{|A|-|B|+1} s_A .
$$

Theorem 2 prints this inversion "for all $B\subseteq X$", but its proof covers only nonempty proper subsets, and the formula fails at $B=X$ (the right-hand side is $-s_X/2\le0$, while $\tilde p_X=\frac12$ when every site is constant) and at $B=\emptyset$; the page restricts it accordingly.

## Sources

- David Bryant, Steffen Klaere, The link between segregation and phylogenetic diversity, arXiv:1008.4625 (2010). <https://doi.org/10.48550/arXiv.1008.4625>. Published version: Journal of Mathematical Biology 64(1-2) (2012), 149–162, <https://doi.org/10.1007/s00285-011-0409-5>; the arXiv version states this result as Theorem 2 (Section 2).
