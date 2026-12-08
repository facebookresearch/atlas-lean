# MSC anchored distance is minus log probability

Under the multispecies coalescent, the species tree fixes the probabilities of quartet topologies in gene trees. This page asks how the anchored distance of a species tree, for one choice of its constants and function, relates to these gene-tree quartet probabilities.

Let $T$ be a species tree on leaf set $\mathcal{L}$ with positive internal branch lengths in coalescent units. For a quartet $Q = \{a,b,u,v\}$ let $\tau(Q)$ be its quartet length (the length of the internal path of $T|_Q$, the tree $T$ restricted to $Q$) and write $ab.uv \in \mathcal{Q}_T$ when $T|_Q$ has topology $ab|uv$, where $\mathcal{Q}_T$ is the set of quartet trees induced by $T$. Let $p(ab.uv)$ be the probability that a gene tree drawn from the multispecies coalescent on species tree $T$ induces $ab|uv$.

For constants $\alpha, \beta > 0$, an increasing function $f$ with $0 < f(x) < \beta$ for $x > 0$, two *anchor* leaves $u, v$ and $a, b \in \mathcal{L} \setminus \{u,v\}$, the anchored distance is

$$D'_{uv}[a,b] = \begin{cases} \beta + \alpha\, \tau(\{a,b,u,v\}), & ab.uv \notin \mathcal{Q}_T,\\ \beta - f\big(\tau(\{a,b,u,v\})\big), & ab.uv \in \mathcal{Q}_T.\end{cases}$$

The MSC-based double anchored distance on $\mathcal{L}\setminus\{u,v\}$ is $D^*_{uv}[a,b] = -\ln p(ab.uv)$.

**Lemma.** Taking $\beta = \ln 3$, $\alpha = 1$ and $f(x) = \ln(3 - 2e^{-x})$ in the definition gives $D'_{uv}[a,b] = D^*_{uv}[a,b] = -\ln p(ab.uv)$ for all anchors $u, v \in \mathcal{L}$ and $a, b \in \mathcal{L}\setminus\{u,v\}$.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Expansion

Under the multispecies coalescent, a quartet with internal species-tree length $\tau$ (coalescent units) has its matching gene-tree topology with probability $1 - \tfrac23 e^{-\tau}$ and each alternative with probability $\tfrac13 e^{-\tau}$. Hence $-\ln p(ab.uv) = \ln 3 + \tau$ when $ab|uv$ is not the species quartet, and $\ln 3 - \ln(3 - 2e^{-\tau})$ when it is, which is exactly the anchored formula with the stated $\alpha, \beta, f$.

## Sources

- E. Sayyari, S. Mirarab, "Anchoring quartet-based phylogenetic distances and applications to species tree reconstruction", BMC Genomics 17 (Suppl. 10) (2016) 783, Lemma 1, <https://doi.org/10.1186/s12864-016-3098-z>, PMCID PMC5123309.
