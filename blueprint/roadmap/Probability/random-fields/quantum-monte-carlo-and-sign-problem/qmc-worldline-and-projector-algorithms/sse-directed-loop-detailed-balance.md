# Detailed balance of SSE directed-loop updates

In the stochastic series expansion, directed-loop vertex updates satisfy exact detailed balance with respect to nonnegative SSE configuration weights whenever the local scattering probabilities solve the directed-loop linear balance equations at every vertex.

Consider a sign-free SSE representation whose nonvanishing bond-operator matrix elements define positive vertex weights $W(s) > 0$ over local $4$-leg spin vertices $s$. A **directed-loop transition rule** assigns to each vertex $s$ and entrance leg $e \in \{1, 2, 3, 4\}$ a probability distribution $P(s, e \to x)$ over exit legs $x \in \{1, 2, 3, 4\}$, transforming $s$ to the vertex $s' = T_{e, x}(s)$ obtained by flipping the spins on legs $e$ and $x$ (so $T_{x, e}(s') = s$). Define the directed-loop weights $a(s, e \to x) := W(s) \, P(s, e \to x) \ge 0$. Suppose the local **directed-loop equations** hold for every vertex $s$ and legs $e, x$:

$$
\sum_{x=1}^{4} a(s, e \to x) = W(s), \qquad a(s, e \to x) = a\bigl(T_{e, x}(s), x \to e\bigr).
$$

Then the Markov chain that chooses a random starting leg uniformly on the SSE vertex graph and propagates the defect until the loop closes satisfies exact detailed balance with respect to the SSE Boltzmann distribution $W(\alpha, S_L) / Z(\beta)$. Moreover, whenever no single vertex weight exceeds the sum of the remaining compatible weights ($W_{\max} \le \sum_{j \ne \max} W_j$), a **bounce-free** solution with $a(s, e \to e) = 0$ exists.

## Proof sketch

For any closed directed loop $\ell$ transforming configuration $C$ into $C'$, the ratio of forward and reverse path probabilities telescopes along the visited vertices as $\prod_{v \in \ell} \frac{P(s_v, e_v \to x_v)}{P(s'_v, x_v \to e_v)} = \prod_{v \in \ell} \frac{a(s_v, e_v \to x_v)/W(s_v)}{a(s'_v, x_v \to e_v)/W(s'_v)} = \frac{W(C')}{W(C)}$ by symmetry $a(s, e \to x) = a(s', x \to e)$. Thus detailed balance holds on the extended configuration-plus-worm space and preserves the closed-loop SSE marginals. Existence of a bounce-free symmetric matrix with prescribed row sums $(W_1, \dots, W_k)$ follows from the triangle inequality $W_{\max} \le \sum_{j \ne \max} W_j$.

## Depends on

- [Stochastic series expansion (SSE) representation](stochastic-series-expansion-representation.md)
- [Detailed balance implies stationarity](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance-is-stationary.md)
- [Markov chain construction theorem](../../../markov-chains/construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

- [Stochastic series expansion (SSE) representation](stochastic-series-expansion-representation.md)
- [Detailed balance implies stationarity](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance-is-stationary.md)

## Sources

- O. F. Syljuåsen and A. W. Sandvik, *Quantum Monte Carlo with directed loops*, Physical Review E 66(4) (2002), 046701, §III–§IV, [DOI:10.1103/PhysRevE.66.046701](https://doi.org/10.1103/PhysRevE.66.046701).
