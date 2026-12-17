# Sample carrier count for a fixed number of sweep origins

In the Ewens approximation for a sample of $n\ge 2$ chromosomes at fixation of a recurrent-mutation sweep, partition the sample labels $1,\ldots,n$ by mutational origin of the beneficial allele. The Ewens parameter is $\Theta_b=2N_eu_b>0$, where $N_e>0$ is the haploid effective population size and $u_b\in(0,1]$ is the per-generation mutation probability from the ancestral to the beneficial allele at the selected site. Let $c(m,h)$ count the permutations of $m\ge 0$ labels with exactly $h$ cycles, for integer $h$, with $c(m,h)=0$ if $h<0$ or $h>m$. Conditional on exactly $k$ blocks, where $2\le k\le n$, a particular partition $\pi$ has probability $\prod_{A\in\pi}(|A|-1)!/c(n,k)$, independent of $\Theta_b$.

For an integer $1\le j\le k-1$, choose a uniformly random $j$-element subset of the blocks conditional on the partition. Let $L$ be the total number of sample labels in the chosen blocks. For every integer $1\le\ell\le n-1$,

$$
\Pr(L=\ell)=\frac{\binom{n}{\ell}\,c(\ell,j)c(n-\ell,k-j)}{\binom{k}{j}\,c(n,k)}.
$$

## Depends on

- [Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Beta-binomial estimation of the beneficial mutation supply from soft sweeps](../../genealogy-based-inference-of-selection/soft-sweeps-from-recurrent-mutation/beta-binomial-estimation-of-the-beneficial-mutation-supply.md)

## Proof depends on

- [Law of the number of alleles](../../ewens-watterson-test/num-alleles-prob-eq.md)

## Sources

- P. S. Pennings and J. Hermisson, “Soft Sweeps III: The Signature of Positive Selection from Recurrent Mutation,” PLoS Genetics 2 (2006), e186, doi:10.1371/journal.pgen.0020186, Analytical Derivations, Frequency distribution of ancestral variation, Equations (9)–(10) and (13)–(14), p. 2010.
