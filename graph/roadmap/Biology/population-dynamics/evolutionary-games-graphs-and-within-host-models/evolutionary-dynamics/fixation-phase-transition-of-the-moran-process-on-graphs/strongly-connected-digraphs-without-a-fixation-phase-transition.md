# Strongly connected digraphs without a fixation phase transition

Consider the Moran process on a strongly connected directed graph $G$: a vertex reproduces with probability proportional to its fitness and places its offspring on a uniformly random out-neighbour. Residents have fitness $1$. Let $f_{G,r}$ be the fixation probability of a single mutant of fitness $r$ placed at a uniformly random vertex.

For integers $k, a \ge 1$ let $G_{k,a}$ have vertices $w_1, \dots, w_{ka}, v_1, \dots, v_k$ and as arcs the union of the arcs of the directed cycle $w_1 w_2 \cdots w_{ka} v_k v_{k-1} \cdots v_1 w_1$ and the arcs from every vertex of $I_i = \{w_{(i-1)a+1}, \dots, w_{ia}\}$ to $v_i$ for each $i \in [k]$, so $|V(G_{k,a})| = k(a+1)$. Each $G_{k,a}$ is strongly connected, since the cycle passes through every vertex.

**Theorem.** Let $r > 1$ and $a = \lceil 4r \rceil$.

1. For every $k \ge 2$, an advantageous mutant of fitness $r$ fixates on $G_{k,a}$ with probability $f_{G_{k,a},r} \le 72 r \log_2(r+1)/|V(G_{k,a})|$.
2. For every $k \ge 7 + \lceil \log_2(5r^2) \rceil$, a disadvantageous mutant of fitness $1/r$ fixates on $G_{k,a}$ with probability $f_{G_{k,a},1/r} \ge 1/\big(|V(G_{k,a})|\,(9r)^{60r^2}\big)$.

## Remarks

The source's claims beyond the statement above. Theorem 3 (Section 1.2) states that a single class $\mathcal G$ of strongly connected digraphs has fixation probability between $1/(C(r)|V(G)|)$ and $C(r)/|V(G)|$ for every $r>0$ and all sufficiently large $G\in\mathcal G$, with $C(r)>0$. The authors propose the class $\{G_{7+\lceil\log_2(5s^2)\rceil,\lceil4s\rceil}:s>1\}$ in the closing paragraph of Section 7.

## Depends on

- [Transition matrix of the Moran process with Bd updating on a weighted graph](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/bd-matrix.md)
- [Fixation probability of a Moran process on mutant sets](../../moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/fixation-prob-from.md)
- [Strongly connected vertices](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md)

## Expansion

Both bounds use the same block size at a given $r>1$. The upper bound uses mutant fitness $r$, and the lower bound uses mutant fitness $1/r$.

## Sources

- Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions of the Moran Process and Algorithmic Consequences*, arXiv:1804.02293v4, Theorem 3 (Section 1.2) and Theorems 60 and 61 (Section 7). <https://doi.org/10.48550/arXiv.1804.02293> Published version: Random Structures & Algorithms 56(3) (2020) 597–647 (online 2019), <https://doi.org/10.1002/rsa.20890>.
