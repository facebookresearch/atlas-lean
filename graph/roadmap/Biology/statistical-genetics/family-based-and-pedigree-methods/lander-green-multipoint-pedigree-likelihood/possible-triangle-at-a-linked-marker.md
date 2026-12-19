# The possible triangle at a linked marker

Suppose that the [affected-pair IBD law](affected-sib-pair-sharing-model.md) $z=(z_0,z_1,z_2)$ at a susceptibility locus lies in the [possible triangle](possible-triangle-vertices.md) $T$. At a marker, each of the four transmissions independently switches the parental copy relative to the susceptibility locus with the same recombination probability $\theta\in[0,1/2]$. These switches are independent of the transmissions and affection statuses at the susceptibility locus.

Let $m_i$ be the probability of sharing $i$ copies identical by descent at the marker given that both sibs are affected. Put $u=\theta^2+(1-\theta)^2$ and $v=1-u$. Then

$$
\begin{aligned}
m_0 &= u^2z_0+uvz_1+v^2z_2,\\
m_1 &= 2uvz_0+(u^2+v^2)z_1+2uvz_2,\\
m_2 &= v^2z_0+uvz_1+u^2z_2.
\end{aligned}
$$

The marker triple also belongs to $T$. At no linkage ($\theta=1/2$) it is $(1/4,1/2,1/4)$.

## Depends on

- [Affected sib pairs at one susceptibility locus](affected-sib-pair-sharing-model.md)
- [Vertices of the possible triangle](possible-triangle-vertices.md)
- [Transition](transition.md)

## Proof depends on

- [The Kronecker form and stochasticity of the transition](transition-kronecker-stochastic.md)

## Sources

- P. Holmans, [*Asymptotic properties of affected-sib-pair linkage analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1682211/), Am. J. Hum. Genet. 52 (1993), Appendix A, pp. 371–372, (A1)–(A3) and the two bounds that follow.
- S. Dudoit and T. P. Speed, [*A score test for linkage using identity by descent data from sibships*](https://doi.org/10.1214/aos/1018031264), Ann. Statist. 27 (1999), §2, pp. 947–949, (2.1)–(2.2), no-linkage law and Table 1.
