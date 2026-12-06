# Sampling formula for parent-independent finite-alleles mutation

Let $K$ be a positive integer, let $\theta>0$, and let $\pi=(\pi_1,\ldots,\pi_K)$ be a probability vector with $\pi_i>0$ for every $i$. Take a sample of $n\ge1$ genes whose genealogy is [Kingman's coalescent](../../../coalescent-theory/partition-valued-kingman-coalescent/kingman-coalescent-on-n-as-a-time-indexed-cadlag.md). Given the genealogy, mutations fall on its branches as [Poisson processes](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md) of rate $\theta/2$ per unit length, independent on distinct branches. At each mutation the allele is redrawn from $\pi$, independently of everything else, so that a mutation changes allele $i$ to allele $j$ with probability $P_{ij}=\pi_j$ for all $i$ and $j$ (parent-independent mutation) and may leave it unchanged. The allele of the most recent common ancestor of the sample is drawn from $\pi$, the stationary distribution of $P=(P_{ij})$, independently of the genealogy and of the mutations, and each gene carries the allele drawn at the last mutation on its line of descent from that ancestor, or the ancestor's allele if there is none. For a sample configuration $\mathbf n=(n_1,\ldots,n_K)$ with $n_1+\cdots+n_K=n$, the probability $q(\mathbf n)$ of any particular ordered sample with configuration $\mathbf n$ and the probability $p(\mathbf n)$ of the configuration are

$$q(\mathbf n)=\frac{1}{(\theta)_n}\prod_{i=1}^K(\theta\pi_i)_{n_i},\qquad p(\mathbf n)=\frac{n!}{n_1!\cdots n_K!}\,q(\mathbf n),$$

where $(x)_m=x(x+1)\cdots(x+m-1)$ is the ascending factorial and $(x)_0=1$.

## Remarks

Jenkins and Song state $q$ as their (4) and $p$ in the display after it, and credit the formula to Wright (1949); Bhaskar and Song state the same $q$ as Wright's one-locus sampling formula for $P_{ab}=\pi_b$. Jenkins and Song define $(x)_n$ for positive integers $n$; the convention $(x)_0=1$, which covers alleles absent from the sample, is that of Bhaskar, Kamm and Song.

The page assumes that the Poisson processes on distinct branches are independent, that each redrawn allele is independent of everything else, and that the ancestor's allele is independent of the genealogy and of the mutations. Durrett describes the model for a coalescent genealogy as "First, we generate the tree, and then we put mutations on each branch according to a Poisson process with rate $\theta/2$" (Section 1.4, p. 32). Bhaskar, Kamm and Song give the probability of a coalescent history $\mathcal H$ with $M$ mutations, in which "the most recent common ancestor has allele $\rho$", as $\pi_\rho$ times a factor $\theta P_{v_iu_i}/(J_i(J_i-1+\theta))$ for the $i$th mutation, from allele $u_i$ to allele $v_i$ running time backwards with $J_i$ lineages, and a factor $2/((n-i+1)(n-i+\theta))$ for the $i$th coalescence (Section 4.3, pp. 415–416).

For an ergodic transition matrix $P$ with stationary distribution $\pi$, not necessarily parent-independent, Bhaskar, Kamm and Song describe the stationary sampling probability of an ordered sample under Kingman's coalescent as the unique solution of a recursion with boundary conditions $q(\mathbf e_i)=\pi_i$, where $\mathbf e_i$ is the configuration of one gene of allele $i$. In the form of Jenkins and Song, their (3), it reads

$$n(n-1+\theta)\,q(\mathbf n)=\sum_{i=1}^Kn_i(n_i-1)\,q(\mathbf n-\mathbf e_i)+\theta\sum_{i=1}^K\sum_{j=1}^Kn_jP_{ij}\,q(\mathbf n-\mathbf e_j+\mathbf e_i),$$

and the formula above is its solution for parent-independent mutation.

Durrett calls the assumption that the mutation rate $\mu_{ij}=\mu_j$ does not depend on the parent allele $i$ parent independent mutation, and explains why it helps: a sample followed backwards in time with $k$ lineages coalesces at rate $k(k-1)/2$, and lineages are killed at rate $k\sum_j\mu_j$, because a mutation determines the allele of that gene and of all its descendants in the sample.

See also [The Dirichlet law is stationary for parent-independent mutation](../../diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/dirichlet-stationary-law-for-parent-independent.md) and [Sampling consistency and exchangeability for diffusion samples](../../diffusion-theory/wright-fisher-diffusion-with-mutation/sampling-consistency-and-exchangeability.md).

## Depends on

- [Kingman's coalescent on the natural numbers](../../../coalescent-theory/partition-valued-kingman-coalescent/kingman-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [Poisson point process with finite intensity](../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)

## Proof depends on

- [The Griffiths–Tavaré sampling recursion](../../../coalescent-theory/site-frequency-spectrum/infinite-sites-sampling-formula/coalescent-likelihood-and-computation/coalescent-sampling-recursion.md)

## Sources

- P. A. Jenkins and Y. S. Song, "Closed-form two-locus sampling distributions: accuracy and universality", *Genetics* 183 (2009), 1087–1103, <https://doi.org/10.1534/genetics.109.107995>, open copy <https://pmc.ncbi.nlm.nih.gov/articles/PMC2778962/>: section "Review of one-locus sampling distributions", finite-alleles PIM model, (3), (4) and the display after (4).
- A. Bhaskar and Y. S. Song, "Closed-form asymptotic sampling distributions under the coalescent with recombination for an arbitrary number of loci", *Advances in Applied Probability* 44 (2012), 391–407, <https://doi.org/10.1239/aap/1339878717>: Section 2.1, p. 393, and the remark after Proposition 1, p. 396.
- A. Bhaskar, J. A. Kamm and Y. S. Song, "Approximate sampling formulae for general finite-alleles models of mutation", *Advances in Applied Probability* 44 (2012), 408–428, <https://doi.org/10.1239/aap/1339878718>: Section 2, p. 410, the recursion (2) and the boundary conditions after it; p. 411, the rising factorial $(x)_{k\uparrow}$ with $(x)_{0\uparrow}=1$; Section 4.3, pp. 415–416, the probability $q(\mathcal H)=\pi_\rho\cdots$ of a coalescent history $\mathcal H$ whose most recent common ancestor has allele $\rho$, with its factors for mutations and coalescences. Open copy of the author manuscript: <https://pmc.ncbi.nlm.nih.gov/articles/PMC3953561/>.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 1.4, p. 32, and Section 8.1.2, pp. 318–319, read in the copy on the author's web page.
