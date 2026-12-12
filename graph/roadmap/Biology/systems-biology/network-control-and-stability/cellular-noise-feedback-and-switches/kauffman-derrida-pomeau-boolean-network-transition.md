# Kauffman and Derrida–Pomeau random Boolean network phase transition

This node covers S. A. Kauffman's random Boolean network model of gene regulation (1969) and the exact annealed-approximation order–chaos phase transition theorem of B. Derrida and Y. Pomeau (1986). Consider a synchronous Boolean network of $N$ genes $x_i(t) \in \{0, 1\}$ where each node receives inputs from $K$ randomly chosen nodes and updates via an independently drawn random Boolean function with output bias $p = \mathbb{P}(f_i = 1) \in (0, 1)$. Track the normalized Hamming distance $d(t) = \frac{1}{N} \sum_{i=1}^N |x_i(t) - y_i(t)|$ between two configurations. Derrida and Pomeau proved that in the annealed large-$N$ limit, $d(t)$ obeys the exact deterministic recursion

$$
d(t + 1) = 2 p (1 - p)\,\bigl(1 - (1 - d(t))^K\bigr),
$$

whose stability at $d = 0$ is governed by the sensitivity $s = 2 p (1 - p) K$. Thus the network undergoes a sharp second-order phase transition at the critical connectivity

$$
K_c = \frac{1}{2 p (1 - p)}
$$

(giving $K_c = 2$ for unbiased functions $p = 1/2$): for $K < K_c$ (ordered phase) small perturbations die out ($d(t) \to 0$), whereas for $K > K_c$ (chaotic phase) perturbations grow exponentially to a strictly positive fixed point $d^* > 0$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of random $N$-$K$ Boolean networks with output bias $p$ and annealed vs. quenched Hamming-distance evolution $d(t)$.
2. Exact derivation of the Derrida–Pomeau annealed recursion $d(t+1) = 2p(1-p)(1 - (1 - d(t))^K)$ as $N \to \infty$.
3. Fixed-point and stability analysis establishing the sharp critical curve $2 p (1 - p) K = 1$ ($K_c = 2$ at $p = 1/2$) separating the ordered, critical, and chaotic regimes.

## Sources

- B. Derrida and Y. Pomeau, "Random networks of automata: a simple annealed approximation", *Europhysics Letters* 1 (1986), 45–49.
- S. A. Kauffman, "Metabolic stability and epigenesis in randomly constructed genetic nets", *Journal of Theoretical Biology* 22 (1969), 437–467.
