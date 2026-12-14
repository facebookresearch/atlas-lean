# Uniqueness of the Markov blanket of disease status

Let $V = \{0, \dots, n-1\}$ index finitely many discrete random variables (SNP genotypes and a disease status $T \in V$) taking values in a common finite nonempty set, and let $G$ be a [Bayesian network](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/bayes-net.md) on $V$: a directed acyclic graph whose edges go from lower to higher indices, with conditional probability tables, and with [joint distribution](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/joint-2.md) $J(x_1, \dots, x_n) = \prod_i J(x_i \mid \mathrm{Pa}(x_i))$. A [Markov blanket](is-markov-blanket.md) of $T$ under $J$ is a set $M \subseteq V \setminus \{T\}$, minimal for inclusion among the sets $S \not\ni T$ such that $T \perp X \mid S$ under $J$ for every $X \notin S \cup \{T\}$. The network is [faithful](../../../../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/faithful.md) to $J$ if, for all pairwise disjoint sets $X, Y, Z \subseteq V$, $X \perp Y \mid Z$ under $J$ exactly when $X$ and $Y$ are [d-separated](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md) by $Z$ in $G$.

If $G$ is faithful to $J$, then:

1. a set $M$ is a Markov blanket of $T$ if and only if $M$ is the [set](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/markov-blanket.md) of parents of $T$, children of $T$ and other parents of children of $T$, excluding $T$; in particular the Markov blanket of $T$ exists and is unique;
2. the conditional law of disease status given all genotypes depends only on the genotypes in the blanket: for every assignment $x$ whose [marginal](../../../../../../Probability/random-fields/conditional-independence-on-finite-configuration/marginal.md) probability on $V \setminus \{T\}$ is nonzero,

    $$\frac{J(x)}{J(x_{V \setminus \{T\}})} = \frac{J(x_{\{T\} \cup \mathrm{MB}(T)})}{J(x_{\mathrm{MB}(T)})},$$

    where $J(x_S)$ is the marginal probability of the values of $x$ on $S$.

Moreover, some Bayesian network on three binary variables with edges $0 \to 2$ and $1 \to 2$ only is faithful to its joint distribution, and in it $1$ belongs to the Markov blanket of $0$ although $0$ and $1$ are independent: a SNP can be marginally independent of disease status and still belong to its blanket as a co-parent of an interaction.

## Remarks

**The source's version.** Han, Park and Chen, Methods, "Markov Blanket", Definition 1 (Faithfulness): "A Bayesian network N and a joint probability distribution J are faithful to each other if and only if every conditional independence entailed by the DAG of N and the Markov Condition is also present in J" (italics not reproduced). The same section, after Theorem 1: "Thus the Markov Blanket learning method is suitable for detection of epistatic interactions in genome-wide case-control studies, e.g., to identify a minimal set of SNPs which may cause the disease for further experiments."

## Sources

- B. Han, M. Park and X.-W. Chen, "A Markov blanket-based method for detecting causal SNPs in GWAS", BMC Bioinformatics 11 (Suppl. 3) (2010), S5, <https://doi.org/10.1186/1471-2105-11-S3-S5>, PMCID PMC2863064. Definition 1, Theorem 1 and the paragraph after it; the theorem is due to J. Pearl, *Probabilistic Reasoning in Intelligent Systems* (1988), and I. Tsamardinos and C. F. Aliferis (2003). The three-variable collider example is derived here.
