# Joint degree generating function of an epidemic percolation network

Let a rooted simple undirected random contact graph have countably many possible vertex labels, with a uniform root conditional on the graph when it is finite. Write $D$ for the root contact degree, $G(s)=\mathbb E[s^D]$ for its probability generating function, and suppose $0<\mu=\mathbb E[D]<\infty$. Assign independent and identically distributed nonnegative periods $\tau_v$ to vertices and independent and identically distributed nonnegative rates $\Lambda_{vw}$ to ordered pairs of distinct vertices. The period family, rate family, and rooted graph are mutually independent. Conditional on the graph, root, periods, and rates, the potential contacts on ordered neighboring pairs are independent, with contact from $v$ to $w$ having probability $1-e^{-\Lambda_{vw}\tau_v}$. Form the epidemic percolation network by keeping a directed edge for a one-way contact, an undirected edge for mutual contacts, and no edge otherwise.

For independent draws $\Lambda$ and $\tau$ from the rate and period laws, put $q(t)=\mathbb E[1-e^{-\Lambda t}]$ for $t\ge 0$ and $T=\mathbb E[q(\tau)]$, and assume $0<T<1$. Let $J,K,M$ be the root's numbers of incoming directed, outgoing directed, and undirected edges. Write $\Phi(x,y,u)=\mathbb E[x^J y^K u^M]$, using $0^0=1$ in the generating functions. For every $(x,y,u)\in[0,1]^3$,

$$
\Phi(x,y,u)=\mathbb E\!\left[G\!\left((1-q(\tau))(1-T)+(1-q(\tau))Tx+q(\tau)(1-T)y+q(\tau)Tu\right)\right].
$$

In particular, $\mathbb E[J]=\mathbb E[K]=\mu T(1-T)$ and $\mathbb E[M]=\mu T^2$.

## Depends on

- [Epidemic percolation network for SIR epidemics](../../../epidemics-on-networks/epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)

## Proof depends on

None.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, doi:10.1103/PhysRevE.76.036113, arXiv:q-bio/0610057v5, Section 2 for the network construction and Section 3.1, equations (3)–(5) and the mean-degree formulas following equation (5).
