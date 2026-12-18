# Curto-Geneson-Morrison graph rules for fixed points of combinatorial threshold-linear networks

For combinatorial threshold-linear networks defined by a directed graph, graph rules determine the fixed-point supports: their number is odd, every sink supports a stable fixed point, and uniform in-degree subsets are supports exactly when no outside node receives too many inputs.

Let $G$ be a simple directed graph on $[n]$ without loops, and let $\dot x = -x + [W x + \theta \mathbf 1]_+$ with $\theta > 0$ and $W_{ij} = -1 + \varepsilon$ if $j \to i$ in $G$, $W_{ij} = -1 - \delta$ if $j \not\to i$, $W_{ii} = 0$, where $0 < \varepsilon < \delta/(\delta + 1)$ and $\delta > 0$ (the legal range). Let $\mathrm{FP}(G)$ be the set of supports of fixed points, which depends only on $G$ for parameters in the legal range and generic otherwise.

**Theorem (Curto, Geneson and Morrison, 2019).** Under the hypotheses above, $|\mathrm{FP}(G)|$ is odd; every sink $v$ of $G$ gives $\{v\} \in \mathrm{FP}(G)$ with a stable fixed point; and if the induced subgraph $G|_\sigma$ has uniform in-degree $d$, then

$$
\sigma \in \mathrm{FP}(G) \iff \text{every } k \notin \sigma \text{ receives at most } d \text{ edges from } \sigma ;
$$

further domination and gluing rules compute $\mathrm{FP}(G)$ from the fixed-point supports of induced subgraphs.

## Depends on

None.

## Proof depends on

- [Acyclic threshold-linear networks have a globally stable fixed point](../../neural-fields-rate-networks-and-oscillators/cycle-structure-and-oscillations-in-threshold-linear-networks/acyclic-threshold-linear-networks-have-a-globally-stable-fixed-point.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. CTLN definition, the legal parameter range and the sign conditions characterizing fixed-point supports.
2. Parity of the number of fixed points by an index argument.
3. Sink, uniform in-degree and domination rules.

## Sources

- [C. Curto, J. Geneson and K. Morrison, *Fixed points of competitive threshold-linear networks*, Neural Comput. 31 (2019), 94-155](https://doi.org/10.1162/neco_a_01151)
