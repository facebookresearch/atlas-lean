# Nonparametric species delimitation cost

Let $G_1, \dots, G_g$ be rooted binary gene trees on (subsets of) a sample set, and let $\mathcal{D}$ be a delimited species tree with species $1, \dots, s$. The **nonparametric delimitation cost** combines two components.

**Gene-tree conflict.** $C_{\mathrm{conf}}(\mathcal{D}) = \sum_{\ell = 1}^{g} \mathrm{dup}(G_\ell, \mathcal{D})$. Under the LCA mapping, a leaf maps to its species and an internal vertex maps to the smallest clade of the species tree containing its children's images; $\mathrm{dup}(G_\ell, \mathcal{D})$ is the number of internal vertices whose image equals a child's image and contains more than one species.

**Excess structure.** Within each species $a$, decompose every gene tree into its maximal subtrees whose samples all belong to $a$, and for each pair of loci $\ell < \ell'$ let $\pi_{a,\ell\ell'}$ be the probability, over two independent random-joining histories, one on the samples of species $a$ in locus $\ell$ and one on those in locus $\ell'$, that the two histories share at least as many rooted triplets as the two observed within-species forests share, where those forests are the maximal subtrees whose samples all lie in $a$. Then

$$C_{\mathrm{str}}(\mathcal{D}) = \frac{1}{g} \sum_{a = 1}^{s} \sum_{\ell < \ell'} \left(\frac{1}{\pi_{a,\ell\ell'}} - 1\right).$$

The **total cost** is $(1 - w) C_{\mathrm{conf}} + w C_{\mathrm{str}}$ with weight $w \in [0, 1]$ (default $1/2$), for $g \ge 1$ loci and every pairwise probability $\pi$ positive; an optional cutoff $c \in [0, 1]$ counts only structure terms with $\pi$ strictly below $c$.

## Expansion

Statement prerequisites:

- [Number of delimited species trees](number-of-delimited-species-trees.md)

## Sources

- B. C. O'Meara, "New heuristic methods for joint species delimitation and species tree inference", Systematic Biology 59 (2010), 59–73, section "Approach 2: nonparametric delimitation", <https://doi.org/10.1093/sysbio/syp077> (PMC5841455).
