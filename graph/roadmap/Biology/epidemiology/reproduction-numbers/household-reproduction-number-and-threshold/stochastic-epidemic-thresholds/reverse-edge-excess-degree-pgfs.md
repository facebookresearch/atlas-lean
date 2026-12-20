# Reverse traversal gives the same excess-degree law for both edge types

Take a rooted simple undirected random contact graph on a countable label set, with a uniform root conditional on the graph when it is finite and a finite, positive mean root contact degree. Assign independent and identically distributed nonnegative vertex periods $\tau_v$ and independent and identically distributed nonnegative rates $\Lambda_{vw}$ on ordered pairs of distinct vertices. The two families and the rooted graph are mutually independent. Given the graph, root, periods, and rates, contacts on ordered neighboring pairs are independent with probabilities $1-e^{-\Lambda_{vw}\tau_v}$. Assume that the marginal contact probability $T=\mathbb E[1-e^{-\Lambda\tau}]$ lies in $(0,1)$, where $\Lambda$ and $\tau$ are independent draws from the rate and period laws.

In the corresponding epidemic percolation network, let $(J,K,M)$ count incoming directed, outgoing directed, and undirected edges at the root. Define $R$ as the probability generating function of $(J,K-1,M)$ under the root law weighted by $K/\mathbb E[K]$, and $U$ as that of $(J,K,M-1)$ under the law weighted by $M/\mathbb E[M]$. The first weighted law counts only $K\ge 1$ and the second only $M\ge 1$. The deleted edge is the one used to arrive at the vertex, either backward along a directed edge or along an undirected edge. Then $R(x,y,u)=U(x,y,u)$ for every $(x,y,u)\in[0,1]^3$.

## Depends on

- [Epidemic percolation network for SIR epidemics](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)

## Proof depends on

- [Joint degree generating function of an epidemic percolation network](reverse-traversal-degree-pgfs.md)

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 3.2, equations (7)–(8), and Section 4, Lemma 1, p. 10.
