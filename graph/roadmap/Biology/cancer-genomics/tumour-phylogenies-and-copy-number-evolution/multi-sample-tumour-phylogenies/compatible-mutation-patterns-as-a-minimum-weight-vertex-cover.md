# Compatible mutation patterns as a minimum-weight vertex cover

**Patterns and compatibility.** Let $S$ be the finite nonempty set of tumour samples of one patient. A mutation pattern is a subset $v \subseteq S$ (a binary vector of length $\lvert S\rvert$), the samples in which a variant is present; $\varnothing$ and $S$ are patterns. Two patterns $v, v'$ are *compatible* if they are nested or disjoint, and *incompatible* otherwise. A family of patterns is *compatible* if its members are pairwise compatible. The *evolutionary conflict graph* $G = (V, E)$ has the $2^{\lvert S\rvert}$ patterns as vertices and an edge between each incompatible pair.

**Pattern likelihoods and weights.** Let $M$ be a finite set of variants, of size $m = \lvert M\rvert$, and let $p_{\mu,s} \in [0,1]$ and $q_{\mu,s} = 1 - p_{\mu,s}$ be the probabilities that the variant $\mu$ is present or absent in the sample $s$. Assuming independence across samples, the likelihood that $\mu$ has pattern $v$ is

$$L_\mu(v) = \prod_{s \in v} p_{\mu,s} \prod_{s \in S \setminus v} q_{\mu,s},$$

and assuming independence across the $m$ variants, $\prod_\mu (1 - L_\mu(v))$ is the probability that *no* variant has pattern $v$. The reliability weight of $v$ is

$$c_v = \frac{1}{m}\Bigl(-\log \prod_{\mu \in M}\bigl(1 - L_\mu(v)\bigr)\Bigr) \ \ge\ 0,$$

where we take $\log 0 = 0$ and set $c_v = 0$ if $m = 0$. For $m \ge 1$ and $L_\mu(v) < 1$ for every $\mu \in M$, the weight $c_v$ agrees with the normalized reliability score $\omega_v$ of Reiter et al., Eq. (5) (not read; unverified).

**Theorem (vertex-cover formulation).** Let $I$ be a family of patterns and let $V \setminus I$ be the set of the other patterns. Then:

1. $I$ is compatible if and only if the character matrix whose columns are the patterns of $I$ (present in exactly the samples of the pattern and absent in an additional normal sample, which carries no somatic variant) has a perfect phylogeny, that is, a tree that realizes the family with the normal sample as root;
2. $I$ is compatible if and only if $V \setminus I$ covers every edge of $G$, that is, is a vertex cover;
3. the greatest total weight $\sum_{v \in I} c_v$ of a compatible family is $\sum_{v \in V} c_v$ minus the least total weight of a vertex cover of $G$;
4. $I$ is a compatible family of the greatest total weight, the most reliable compatible family, if and only if $V \setminus I$ is a vertex cover of the least total weight, that is, an optimal solution of

$$\min \sum_{i \in V} c_i x_i \quad \text{subject to}\quad x_i + x_j \ge 1 \ \ \forall (i, j) \in E, \qquad x_i \in \{0, 1\}.$$

Related pages: [Compatible clusters are nested or disjoint](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-iff-nested-or-disjoint.md); [Perfect phylogeny and the four-gamete condition](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md).

The theorem takes the presence probabilities $p_{\mu,s}$ as inputs. For the probability model and the vertex-cover formulation, see Reiter et al., Methods (not read; unverified).

## Sources

- J. G. Reiter, A. P. Makohon-Moore, J. M. Gerold, I. Bozic, K. Chatterjee, C. A. Iacobuzio-Donahue, B. Vogelstein, M. A. Nowak, *Reconstructing metastatic seeding patterns of human cancers*, Nature Communications 8 (2017), 14114, <https://doi.org/10.1038/ncomms14114>, PMCID PMC5290319. Methods, "Bayesian inference model" (posterior presence and absence probabilities, pattern likelihood, reliability score), "Identifying evolutionarily compatible mutation patterns" (conflict graph, integer program, equivalence with minimum vertex cover; inapproximability stated there and proved in Supplementary Methods, Theorem 1), and "Inferring evolutionary trees". (not read; unverified)
- I. Dinur, S. Safra, *On the hardness of approximating minimum vertex cover*, Annals of Mathematics 162 (2005), 439–485, <https://doi.org/10.4007/annals.2005.162.439>.
