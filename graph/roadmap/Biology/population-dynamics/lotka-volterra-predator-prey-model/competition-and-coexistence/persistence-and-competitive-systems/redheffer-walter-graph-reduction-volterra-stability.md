# Redheffer-Walter graph-reduction criterion for global stability of generalized Volterra systems

For dissipative generalized Volterra prey–predator systems, if marks propagating from self-regulated species through the interaction graph reach every species, then the interior equilibrium is globally asymptotically stable.

Let $x_i' = x_i\sum_{j=1}^n a_{ij}(x_j - p_j)$, $1 \le i \le n$, on $(0, \infty)^n$ with $p \in (0, \infty)^n$, and assume there is a positive diagonal $D = \operatorname{diag}(d_i)$ with $d_ia_{ij} = -d_ja_{ji}$ for $i \ne j$ and $a_{ii} \le 0$ (generalized Volterra prey–predator structure). The interaction graph has vertices $1, \dots, n$ and an edge $\{i, j\}$ when $a_{ij} \ne 0$. Reduction: first mark every $i$ with $a_{ii} < 0$; then, repeatedly, if a marked vertex has exactly one unmarked neighbour, mark that neighbour.

**Theorem (Redheffer and Walter, 1984).** If the reduction marks every vertex, then $p$ is globally asymptotically stable in $(0, \infty)^n$. Indeed $V(x) = \sum_i d_i(x_i - p_i - p_i\ln(x_i/p_i))$ satisfies

$$
\dot V = \sum_{i=1}^n d_ia_{ii}(x_i - p_i)^2 \le 0,
$$

so every orbit is bounded with omega-limit set in the largest invariant subset of $\{\dot V = 0\}$, on which marked coordinates equal $p_i$; the propagation rule passes this to each newly marked vertex, because $x_i \equiv p_i$ forces $a_{ik}(x_k - p_k) \equiv 0$ for its unique unmarked neighbour $k$. The source adds further reduction rules that sharpen the criterion; the rule above gives a sufficient condition, and it is not necessary for an individual matrix.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [First integral of the Lotka–Volterra system](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/first-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Generalized Volterra prey–predator systems, the Volterra Lyapunov function and the dissipation identity.
2. LaSalle's invariance principle and the propagation of marks through the interaction graph.
3. Global asymptotic stability under complete reduction, and the further reduction rules of the source.

## Sources

- [R. Redheffer and W. Walter, *Solution of the stability problem for a class of generalized Volterra prey-predator systems*, J. Differential Equations 52 (1984), 245-263](https://doi.org/10.1016/0022-0396%2884%2990179-7)
