# Necessity in Blackwell's theorem: failure of the response condition gives a uniform distance gap

Let $I, J$ be finite with $I$ nonempty, $m : I \times J \to E$ a vector payoff into a real inner product space and $S \subseteq E$ nonempty, complete and convex. For $p \in \Delta(I)$ and $q \in \Delta(J)$ write $m(p, q) = \sum_{i,j} p_i q_j\, m(i, j)$. The response condition for $(m, S)$ says that for every $q \in \Delta(J)$ there is $p \in \Delta(I)$ with $m(p, q) \in S$. If the response condition fails for $(m, S)$, then there are a fixed mixed strategy $q \in \Delta(J)$ and $\delta > 0$ such that for every horizon $T \ge 1$ and every sequence $p_0, \ldots, p_{T-1} \in \Delta(I)$,

$$
\mathrm{dist}\Big(\frac1T \sum_{t<T} m(p_t, q),\ S\Big) \ge \delta .
$$

## Expansion

Statement prerequisites:

- [Blackwell's characterization: response condition iff every containing halfspace is forceable](blackwell-response-halfspace-equivalence.md)

Proof prerequisites:

- [Blackwell's characterization: response condition iff every containing halfspace is forceable](blackwell-response-halfspace-equivalence.md)

## Sources

- David Blackwell, "An analog of the minimax theorem for vector payoffs", Pacific Journal of Mathematics, 1956.
