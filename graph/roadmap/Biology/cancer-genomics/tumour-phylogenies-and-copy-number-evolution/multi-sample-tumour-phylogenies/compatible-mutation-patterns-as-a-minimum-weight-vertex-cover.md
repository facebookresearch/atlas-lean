# Compatible mutation patterns as a minimum-weight vertex cover

**Patterns and compatibility.** Let $S$ be the finite nonempty set of tumour samples of one patient. A mutation pattern is a subset $v \subseteq S$ (a binary vector of length $\lvert S\rvert$), the samples in which a variant is present; $\varnothing$ and $S$ are patterns. Two patterns $v, v'$ are *compatible* if they are nested or disjoint, and *incompatible* otherwise. A family of patterns is *compatible* if its members are pairwise compatible. The *evolutionary conflict graph* $G = (V, E)$ has the $2^{\lvert S\rvert}$ patterns as vertices and an edge between each incompatible pair.

**Pattern likelihoods and weights.** Let $M$ be a finite set of variants, of size $m = \lvert M\rvert$, and let $p_{\mu,s} \in [0,1]$ and $q_{\mu,s} = 1 - p_{\mu,s}$ be the probabilities that the variant $\mu$ is present or absent in the sample $s$. Assuming independence across samples, the likelihood that $\mu$ has pattern $v$ is

$$L_\mu(v) = \prod_{s \in v} p_{\mu,s} \prod_{s \in S \setminus v} q_{\mu,s},$$

and assuming independence across the $m$ variants, $\prod_\mu (1 - L_\mu(v))$ is the probability that *no* variant has pattern $v$. The reliability weight of $v$ is

$$c_v = \frac{1}{m}\Bigl(-\log \prod_{\mu \in M}\bigl(1 - L_\mu(v)\bigr)\Bigr) \ \ge\ 0,$$

with the conventions $\log 0 = 0$ and $c_v = 0$ when $m = 0$, so that $c_v$ is the source's finite score exactly when $m \ge 1$ and $L_\mu(v) < 1$ for every variant $\mu$.

**Theorem (vertex-cover formulation).** Let $I$ be a family of patterns and let $V \setminus I$ be the set of the other patterns. Then:

1. $I$ is compatible if and only if the character matrix whose columns are the patterns of $I$ (present in exactly the samples of the pattern and absent in an additional normal sample, which carries no somatic variant) has a perfect phylogeny, that is, a tree that realizes the family with the normal sample as root;
2. $I$ is compatible if and only if $V \setminus I$ covers every edge of $G$, that is, is a vertex cover;
3. the greatest total weight $\sum_{v \in I} c_v$ of a compatible family is $\sum_{v \in V} c_v$ minus the least total weight of a vertex cover of $G$;
4. $I$ is a compatible family of the greatest total weight, the most reliable compatible family, if and only if $V \setminus I$ is a vertex cover of the least total weight, that is, an optimal solution of

$$\min \sum_{i \in V} c_i x_i \quad \text{subject to}\quad x_i + x_j \ge 1 \ \ \forall (i, j) \in E, \qquad x_i \in \{0, 1\}.$$

The source's reliability score is $\omega_v = m\,c_v$ (it also normalizes by $m$ in practice); scaling all weights by a positive factor changes none of the optimal families.

Related pages: [Compatible clusters are nested or disjoint](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-iff-nested-or-disjoint.md); [Perfect phylogeny and the four-gamete condition](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md).

## Expansion

A set $X$ is a vertex cover exactly when no edge has both ends outside $X$, i.e. when $V \setminus X$ is an independent set of $G$, which by construction is a pairwise compatible family. Total weight is fixed, so minimizing the weight of $X$ maximizes the weight of the retained compatible family. A pairwise nested-or-disjoint family of subsets of $S$ is a hierarchy, and hierarchies are exactly the cluster systems of rooted trees, which gives the tree. The reliability score is large when some variant is confidently assigned to $v$ (any $L_\mu(v)$ near $1$ makes $1 - L_\mu(v)$ near $0$), and accumulates weak support from many variants, so uncertain presence calls in low-purity or low-coverage samples lower all pattern likelihoods instead of forcing a hard call. The inapproximability bound is the Dinur–Safra bound for vertex cover transferred through the equivalence; integer linear programming nevertheless solves instances of this size exactly. Highly reliable patterns that remain in conflict can indicate mixed samples containing subclones with distinct evolutionary histories.

## Remarks

The source's claims beyond the statement above. On the probabilities $p_{\mu,s}$: "we extract posterior probabilities for the presence and absence of a variant in a sample from a Bayesian binomial likelihood model of error-prone sequencing." (Methods, "Bayesian inference model".) On hardness: "In the Supplementary Information we prove that finding these mutation patterns is equivalent to solving the Minimum Vertex Cover problem; one of Karp's original 21 NP-complete problems" and "We prove that an approximation algorithm that would guarantee that its solution is at most 36.06% worse than the optimal solution cannot exist unless the complexity class P=NP (Supplementary Methods, Theorem 1)." (Methods, "Identifying evolutionarily compatible mutation patterns".) On the tree: "In quadratic time of the input size we construct a unique phylogeny" from the compatible patterns once each variant is assigned to its most likely compatible pattern. (Methods, "Inferring evolutionary trees".)

## Sources

- J. G. Reiter, A. P. Makohon-Moore, J. M. Gerold, I. Bozic, K. Chatterjee, C. A. Iacobuzio-Donahue, B. Vogelstein, M. A. Nowak, *Reconstructing metastatic seeding patterns of human cancers*, Nature Communications 8 (2017), 14114, <https://doi.org/10.1038/ncomms14114>, PMCID PMC5290319. Methods, "Bayesian inference model" (posterior presence and absence probabilities, pattern likelihood, reliability score), "Identifying evolutionarily compatible mutation patterns" (conflict graph, integer program, equivalence with minimum vertex cover; inapproximability stated there and proved in Supplementary Methods, Theorem 1), and "Inferring evolutionary trees".
- I. Dinur, S. Safra, *On the hardness of approximating minimum vertex cover*, Annals of Mathematics 162 (2005), 439–485, <https://doi.org/10.4007/annals.2005.162.439>.
