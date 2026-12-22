# The root in-component and bond cluster have the same size generating function

Take a rooted simple undirected random contact graph on a countable label set, with a uniform root conditional on the graph when it is finite. Let $G$ be the probability generating function of the root contact degree and let $0<\mu=G'(1)<\infty$, with the derivative taken from the left. Assign independent and identically distributed nonnegative vertex periods $\tau_v$ and independent and identically distributed nonnegative rates $\Lambda_{vw}$ on ordered pairs of distinct vertices. The two families and the rooted graph are mutually independent. Given the graph, root, periods, and rates, contacts on ordered neighboring pairs are independent with probabilities $1-e^{-\Lambda_{vw}\tau_v}$. Put $T=\mathbb E[1-e^{-\Lambda\tau}]\in(0,1)$ for independent draws $\Lambda$ and $\tau$ from the rate and period laws.

In the corresponding epidemic percolation network, write $\Phi$ for the joint probability generating function of the root's incoming directed, outgoing directed, and undirected edge counts $(J,K,M)$. Let $R$ be the generating function of $(J,K-1,M)$ under the root law weighted by $K/\mathbb E[K]$ and $U$ that of $(J,K,M-1)$ under the law weighted by $M/\mathbb E[M]$, in each case restricting to positive weights. For $z\in[0,1]$, let $(a,b)$ be the coordinatewise least solution in $[0,1]^2$ of $a=zR(a,1,b)$ and $b=zU(a,1,b)$, and let $c$ be the least solution in $[0,1]$ of $c=zG'(1-T+Tc)/\mu$. In the branching model with independent descendant branches, the root in-component has finite-size generating function $H_{\mathrm{in}}(z)=z\Phi(a,1,b)$; the in-component consists of the vertices that can reach the root along directed edges in their given direction and undirected edges in either direction. The corresponding root cluster with independent bond occupation of probability $T$ has finite-size generating function $H_0(z)=zG(1-T+Tc)$. Both counts include the root and omit infinite sizes. Then $H_{\mathrm{in}}(z)=H_0(z)$ for every $z\in[0,1]$.

## Depends on

- [Epidemic percolation network for SIR epidemics](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)
- [Outbreak size and epidemic probability under bond percolation on a configuration-model network](../../../epidemics-on-networks/stochastic-network-spatial-and-vector-models/bond-percolation-epidemics-on-configuration-networks/outbreak-size-and-epidemic-probability-under-bond-percolation.md)

## Proof depends on

- [Joint degree generating function of an epidemic percolation network](reverse-traversal-degree-pgfs.md)
- [In-component edge generating functions equal the bond-percolation edge generating function](edge-in-component-bond-pgf.md)

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 3.2.2, equation (14c), and Section 4, equation (19) and Theorem 3, pp. 10–11.
