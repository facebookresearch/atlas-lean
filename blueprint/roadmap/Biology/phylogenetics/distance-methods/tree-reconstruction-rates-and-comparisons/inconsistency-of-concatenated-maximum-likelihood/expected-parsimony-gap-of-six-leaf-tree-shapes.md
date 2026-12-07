# Expected parsimony gap of six-leaf tree shapes

This page compares the two unrooted binary tree shapes on six leaves. A site pattern is generated on a coalescent tree under the infinite-alleles model with a small mutation rate. The question is how the expected parsimony scores of the pattern on the two shapes differ.

**Setting.** A cherry is a pair of leaves joined to the same internal vertex. The caterpillar $Z$ is the unrooted binary shape on six leaves with two cherries, and the symmetric tree $Y$ is the one with three cherries. A Kingman coalescent tree on the six leaves is a random genealogy in which each pair of lineages coalesces at rate $1$. In the infinite-alleles model, mutations fall on the branches of this tree as a Poisson process with scaled mutation rate $\theta = 4N\mu$ (with $N$ the population size and $\mu$ the per-generation mutation rate), and each mutation creates an allele not seen before. A site pattern $\chi$ records the allele of each leaf. For a binary tree topology $W$, the parsimony score $\mathrm{pars}_W(\chi)$ is the least number of edges of $W$ whose two ends carry different states, over all assignments of states to the internal vertices that agree with $\chi$ at the leaves. $\mathbb E$ is the expectation under the infinite-alleles model on the coalescent tree, and $O(\epsilon^2)$ is a term bounded by a constant times $\epsilon^2$ as $\epsilon \to 0$.

**Lemma.** For the two unrooted binary shapes on six leaves, the caterpillar $Z$ (two cherries) and the symmetric tree $Y$ (three cherries), consider a site pattern $\chi$ generated on a Kingman coalescent tree on the six leaves under the infinite-alleles model with small scaled mutation rate $\theta = \epsilon$. Then $\mathbb E\bigl[\mathrm{pars}_Z(\chi) - \mathrm{pars}_Y(\chi)\bigr] = \frac{1}{60}\,\epsilon + O(\epsilon^2)$, where $\mathrm{pars}_W(\chi)$ is the parsimony score of $\chi$ on $W$.

Ewens' sampling formula gives the probability that a sample of $n$ leaves has $a_j$ alleles carried by exactly $j$ leaves, for $j = 1, \dots, n$: $P_{\theta,n}(a_1,\dots,a_n) = \frac{n!}{\theta(\theta+1)\cdots(\theta+n-1)}\prod_{j=1}^n \frac{(\theta/j)^{a_j}}{a_j!}$. By Ewens' sampling formula, the allele configurations with one allele of size $2$ and one of size $4$, and with two alleles of size $3$, have probabilities $\frac34\epsilon + O(\epsilon^2)$ and $\frac13\epsilon + O(\epsilon^2)$.

## Expansion

At low substitution rates, the per-site log-likelihood of a tree is, up to a common factor, $-\log(1/\theta)$ times the parsimony score plus lower-order terms. The tree with the smaller expected parsimony score therefore wins once there are many sites. The lemma shows that the shape $Y$ scores better than the shape $Z$ by an amount of order $\epsilon$.

## Sources

- Sebastien Roch, Mike Steel, "Likelihood-based tree reconstruction on a concatenation of alignments can be positively misleading", arXiv (2014). Section 3, Proposition 1 (with Eqns. (1) and (2)). <https://doi.org/10.48550/arXiv.1409.2051>. Published version: "Likelihood-based tree reconstruction on a concatenation of aligned sequence data sets can be statistically inconsistent", Theoretical Population Biology 100 (2015), 56–62, <https://doi.org/10.1016/j.tpb.2014.12.005>; the locator above refers to the arXiv version.
