# Curto-Morrison stable fixed-point supports of symmetric threshold-linear networks form an antichain

In a nondegenerate symmetric threshold-linear network, no support of a stable fixed point properly contains another: the stable supports form an antichain, which bounds the number of stable fixed points by the Sperner number.

Let $\dot x = -x + [W x + b]_+$ on $\mathbb{R}^n_{\ge 0}$ with $W$ symmetric, $W_{ii} = 0$ and $b \in \mathbb{R}^n$, and assume nondegeneracy: every principal submatrix of $I - W$ is nonsingular, and at every fixed point $x^*$ the argument $(W x^* + b)_k$ is nonzero for each $k$ outside the support of $x^*$. Let $\mathcal S \subseteq 2^{[n]}$ be the set of supports of stable fixed points.

**Theorem (Curto and Morrison, 2016).** Under the hypotheses above, $\mathcal S$ is an antichain: if $\sigma, \tau \in \mathcal S$ then $\sigma \not\subsetneq \tau$; consequently

$$
|\mathcal S| \le \binom{n}{\lfloor n/2 \rfloor} .
$$

The authors interpret the antichain property as a form of pattern completion and give conditions for graph-built networks under which partial activation is completed; no unconditional dynamical completion statement is made here. Trajectories from partial initial states need not reach a stable fixed point: for $n = 2$, $W_{12} = W_{21} = -2$, $b = (1,1)$, both singletons are stable supports, but the solution from $(0,0)$ stays on the diagonal and converges to the unstable fixed point $(1/3, 1/3)$.

## Depends on

- [Curto-Degeratu-Itskov permitted sets of symmetric threshold-linear networks are clique complexes](curto-degeratu-itskov-flexible-memory-permitted-sets.md)

## Proof depends on

- [Curto-Degeratu-Itskov permitted sets of symmetric threshold-linear networks are clique complexes](curto-degeratu-itskov-flexible-memory-permitted-sets.md)
- [Cohen–Grossberg Lyapunov function for competitive networks](../../hopfield-networks/cohen-grossberg-theorem-global-lyapunov-function-and-convergence-for-s.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Characterization of stable supports of symmetric networks by positive definiteness of principal submatrices of I - W and sign conditions.
2. Antichain theorem using the energy function and interlacing of principal submatrices.
3. Sperner bound, the interpretation as pattern completion, and the two-neuron counterexample to unconditional dynamical completion.

## Sources

- [C. Curto and K. Morrison, *Pattern completion in symmetric threshold-linear networks*, Neural Comput. 28 (2016), 2825-2852](https://doi.org/10.1162/NECO_a_00869)
