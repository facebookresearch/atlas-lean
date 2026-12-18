# In-component edge generating functions equal the bond-percolation edge generating function

Take a rooted simple undirected random contact graph on a countable label set, with a uniform root conditional on the graph when it is finite. Let $G$ be the probability generating function of the root contact degree and let $0<\mu=G'(1)<\infty$, with the derivative taken from the left. Assign independent and identically distributed nonnegative vertex periods $\tau_v$ and independent and identically distributed nonnegative rates $\Lambda_{vw}$ on ordered pairs of distinct vertices. The two families and the rooted graph are mutually independent. Given the graph, root, periods, and rates, contacts on ordered neighboring pairs are independent with probabilities $1-e^{-\Lambda_{vw}\tau_v}$. Put $T=\mathbb E[1-e^{-\Lambda\tau}]\in(0,1)$ for independent draws $\Lambda$ and $\tau$ from the rate and period laws.

In the corresponding epidemic percolation network, let $(J,K,M)$ count the root's incoming directed, outgoing directed, and undirected edges. Let $R$ be the probability generating function of $(J,K-1,M)$ under the root law weighted by $K/\mathbb E[K]$ and $U$ that of $(J,K,M-1)$ under the law weighted by $M/\mathbb E[M]$, in each case restricting to positive weights. In the branching model with independent descendant branches, for $z\in[0,1]$ let $(A(z),B(z))$ be the coordinatewise least solution in $[0,1]^2$ of

$$
A(z)=zR(A(z),1,B(z)),\qquad B(z)=zU(A(z),1,B(z)).
$$

These generating functions count vertices reached by following directed edges backward and undirected edges in either direction, after arrival along a directed or undirected edge, respectively. The count includes the arrival vertex and excludes traversal back along the arrival edge. For independent bond occupation with probability $T$ in the corresponding branching model, let $C(z)$ be the least solution in $[0,1]$ of $C(z)=zG'(1-T+TC(z))/\mu$, the generating function after arrival along an occupied edge. All three generating functions count only finite sizes. Then $A(z)=B(z)=C(z)$ for every $z\in[0,1]$.

## Depends on

- [Epidemic percolation network for SIR epidemics](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)
- [Outbreak size and epidemic probability under bond percolation on a configuration-model network](../../../epidemics-on-networks/stochastic-network-spatial-and-vector-models/bond-percolation-epidemics-on-configuration-networks/outbreak-size-and-epidemic-probability-under-bond-percolation.md)

## Proof depends on

- [Joint degree generating function of an epidemic percolation network](reverse-traversal-degree-pgfs.md)
- [Reverse traversal gives the same excess-degree law for both edge types](reverse-edge-excess-degree-pgfs.md)

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 3.2.2, equations (14a)–(14b), and Section 4, equation (18) and Lemma 2, pp. 10–11.
