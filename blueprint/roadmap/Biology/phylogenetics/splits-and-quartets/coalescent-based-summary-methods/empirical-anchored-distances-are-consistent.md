# Empirical anchored distances are consistent

True gene-tree quartet probabilities are unknown, so in practice they are estimated from a finite sample of gene trees. This page asks whether MSC-based anchored distances built from such estimates, followed by a distance method, recover the species tree as the number of gene trees grows.

Let $T$ be a species tree on leaf set $\mathcal{L}$ with positive internal branch lengths in coalescent units. For $\mathcal{L}' \subseteq \mathcal{L}$, $T|_{\mathcal{L}'}$ denotes $T$ restricted to the leaf set $\mathcal{L}'$. Write $ab.uv$ for the quartet topology $ab|uv$, and let $p(ab.uv)$ be the probability that a gene tree drawn from the multispecies coalescent on species tree $T$ induces $ab|uv$. The MSC-based anchored matrices are $D^*_{uv}[a,b] = -\ln p(ab.uv)$ on $\mathcal{L}\setminus\{u,v\}$, $D^*_v[a,b] = \sum_{u \in \mathcal{L}\setminus\{a,b,v\}} -\ln p(ab.uv)$ on $\mathcal{L}\setminus\{v\}$, and $D^*[a,b] = \sum_{v \in \mathcal{L}\setminus\{a,b\}}\sum_{u \in \mathcal{L}\setminus\{a,b,v\}} -\ln p(ab.uv)$ on $\mathcal{L}$. Write $\mathcal{L}_M$ for the leaf set of the chosen matrix: $\mathcal{L}\setminus\{u,v\}$ for $D^*_{uv}$, $\mathcal{L}\setminus\{v\}$ for $D^*_v$, and $\mathcal{L}$ for $D^*$.

Given a random sample of $k$ error-free gene trees from the multispecies coalescent on $T$, the empirical quartet frequency is $\bar p(ab.uv) = \frac1k \big|\{t : ab.uv \in \mathcal{Q}_t\}\big|$, where $\mathcal{Q}_t$ is the set of quartet trees induced by gene tree $t$. These frequencies replace $p$ in the chosen matrix, and the distance method runs on the resulting matrix on $\mathcal{L}_M$. A *distance method* takes a distance matrix on a leaf set and returns a tree on that leaf set. It is a *consistent distance method* (with a safety radius) when, for every additive matrix, there is a positive radius such that every input within that radius of the matrix gives the topology of the matrix's tree. Here a *statistically consistent summary method* returns a tree topology on $\mathcal{L}_M$ that converges in probability to the topology of $T|_{\mathcal{L}_M}$ as $k \to \infty$. For $D^*$, whose leaf set is $\mathcal{L}$, this is the topology of $T$ itself.

**Theorem.** For each of the matrices $D^*_{uv}$, $D^*_v$ and $D^*$ on its leaf set $\mathcal{L}_M$: Replacing $p$ by empirical quartet frequencies in $k$ gene trees and running a consistent distance method (such as neighbor joining) gives a statistically consistent summary method as $k \to \infty$, that is, a consistent estimator of the topology of $T|_{\mathcal{L}_M}$.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [MSC anchored matrices give the species tree](msc-anchored-matrices-give-the-species-tree.md)

## Sources

- E. Sayyari, S. Mirarab, "Anchoring quartet-based phylogenetic distances and applications to species tree reconstruction", BMC Genomics 17 (Suppl. 10) (2016) 783, unnumbered statement following Theorem 3 (proof omitted), <https://doi.org/10.1186/s12864-016-3098-z>, PMCID PMC5123309.
