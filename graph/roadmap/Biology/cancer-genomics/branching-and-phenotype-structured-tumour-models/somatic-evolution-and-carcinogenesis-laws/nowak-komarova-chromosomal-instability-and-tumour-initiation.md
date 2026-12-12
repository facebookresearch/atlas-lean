# Nowak-Komarova-Sengupta et al. theorem on the role of chromosomal instability in tumour initiation

In small stem-cell compartments, mutations causing chromosomal instability are expected to arise before inactivation of the first tumour-suppressor allele, even if they are costly to cells, once a small number of instability genes exist.

Consider a compartment of $N$ cells under Moran dynamics with a tumour-suppressor gene (TSG) whose two alleles are inactivated sequentially: the first by point mutation at rate $u$ per allele per division, the second by mutation or loss of heterozygosity at rate $p_0$ in chromosomally stable cells and $p_1 \gg p_0$ in cells with chromosomal instability (CIN). CIN arises by mutation in any of $n_c$ CIN genes at rate $u_c$ each and may carry a fitness cost $r \le 1$.

**Theorem (Nowak–Komarova–Sengupta–Jallepalli–Shih–Vogelstein–Lengauer 2002).** Under the hypotheses above the waiting time to TSG inactivation is dominated by stochastic tunnelling, and the probability that the cell lineage inactivating the TSG has CIN is

$$
\mathbb{P}(\text{CIN before TSG inactivation}) = \frac{Q}{1 + Q}, \qquad Q = Q(N, n_c, u_c, u, p_0, p_1, r) ,
$$

with an explicit ratio $Q$ of tunnelling rates through the CIN and non-CIN routes; $Q$ increases with $n_c u_c$ and $p_1/p_0$, and for realistic rates in compartments of a few stem cells a small number of CIN genes already makes the CIN-first probability close to one.

## Depends on

None.

## Proof depends on

- [Fixation probability of the Moran process](../../../../Biology/population-genetics/moran-model/moran-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Compartment model with tumour-suppressor alleles and CIN genes
2. Stochastic tunnelling rates for sequential inactivation with and without CIN
3. Comparison of routes and the probability that CIN arises first

## Sources

- [M. A. Nowak, N. L. Komarova, A. Sengupta, P. V. Jallepalli, I.-M. Shih, B. Vogelstein and C. Lengauer, *The role of chromosomal instability in tumor initiation*, Proc. Natl. Acad. Sci. USA 99 (2002), 16226-16231](https://doi.org/10.1073/pnas.202617399)
