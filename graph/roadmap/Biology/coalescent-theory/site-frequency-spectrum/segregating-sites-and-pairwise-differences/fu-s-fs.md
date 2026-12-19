# Fu's $F_s$ statistic

Let $n \ge 1$ be the number of sequences in a sample, $m \in \{1, \dots, n\}$ the number of distinct alleles (haplotypes) among them, and $\theta > 0$; in applications $\theta$ is the average number of pairwise nucleotide differences of the sample, $\theta_\pi$. Put

$$S'_{n,m}(\theta) = \frac{1}{\theta^{(n)}} \sum_{k=m}^{n} \Bigl[{n \atop k}\Bigr] \theta^k,$$

where $[{n \atop k}]$ is the unsigned Stirling number of the first kind and $\theta^{(n)} = \theta(\theta + 1) \cdots (\theta + n - 1)$. By the [law of the number of alleles](../../../detecting-selection/ewens-watterson-test/num-alleles-prob-eq.md), $S'_{n,m}(\theta) = P_\theta(K \ge m)$ is the probability that a sample of $n$ genes under the Ewens sampling formula carries at least $m$ distinct alleles. When $S'_{n,m}(\theta) < 1$, **Fu's statistic** is

$$F_s = \ln \frac{S'_{n,m}(\theta)}{1 - S'_{n,m}(\theta)}.$$

## Remarks

The source's claims beyond the statement above. After its equation (5): "Fu’s $Fs$ thus measures the probability of finding a more extreme (equal or higher) number of alleles than actually observed."

## Depends on

- [Probability of a given number of alleles under the Ewens formula](../../../detecting-selection/ewens-watterson-test/num-alleles-prob.md)
- [Law of the number of alleles](../../../detecting-selection/ewens-watterson-test/num-alleles-prob-eq.md)

## Proof depends on

None.

## Sources

- S. L. Chen and N. M. Temme, Faster and more accurate algorithm for calculating population genetics statistics requiring sums of Stirling numbers of the first kind, *G3 Genes|Genomes|Genetics* 10 (2020), no. 11, 3959, section "General definitions", equations (2)–(5) and the sentence after (5) (equations (2.2)–(2.5) of the preprint). <https://academic.oup.com/g3journal/article/10/11/3959/6048628>, preprint <https://arxiv.org/abs/2003.05228>
- Original result: Y.-X. Fu, Statistical tests of neutrality of mutations against population growth, hitchhiking and background selection, *Genetics* 147 (1997), 915–925, abstract. <https://doi.org/10.1093/genetics/147.2.915>
