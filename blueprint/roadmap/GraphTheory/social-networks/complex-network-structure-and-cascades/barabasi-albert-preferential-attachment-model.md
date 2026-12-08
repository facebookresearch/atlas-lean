# Barabási–Albert preferential attachment model

The rigorous Bollobás–Riordan–Spencer–Tusnády (LCD) formulation of the **Barabási–Albert preferential attachment model** constructs a growing random multigraph sequence $(G_m^{(t)})_{t \ge 1}$ with integer parameter $m \ge 1$ in which each arriving vertex attaches $m$ edges sequentially to existing vertices (or itself) with probabilities proportional to current degrees.

## Definition

1. (**Single-edge process $m = 1$.**) Define a sequence of random multigraphs $(G_1^{(s)})_{s \ge 1}$ on vertex sets $\{v_1, \dots, v_s\}$ recursively:
   - $G_1^{(1)}$ consists of vertex $v_1$ with one self-loop (so $d_{G_1^{(1)}}(v_1) = 2$).
   - Given $G_1^{(s-1)}$ ($s \ge 2$), add vertex $v_s$ and one edge from $v_s$ to a random target $v_i \in \{v_1, \dots, v_s\}$ chosen with probability

    $$
    \mathbb{P}\bigl(v_s \to v_i \mid G_1^{(s-1)}\bigr) = \begin{cases} \dfrac{d_{G_1^{(s-1)}}(v_i)}{2s - 1} & \text{if } 1 \le i \le s - 1, \\[8pt] \dfrac{1}{2s - 1} & \text{if } i = s. \end{cases}
    $$

   Since $\sum_{i=1}^{s-1} d_{G_1^{(s-1)}}(v_i) = 2(s - 1)$, these probabilities sum to $1$, and after step $s$ the total degree equals $2s$.

2. (**General parameter $m \ge 1$.**) For any integer $m \ge 1$ and $t \ge 1$, the **preferential attachment graph** $G_m^{(t)}$ on $t$ vertices $\{w_1, \dots, w_t\}$ is obtained from $G_1^{(mt)}$ by identifying each consecutive block of $m$ vertices $\{v_{(j-1)m+1}, \dots, v_{jm}\}$ into a single vertex $w_j$ ($1 \le j \le t$), preserving all incident edges as a multigraph with $mt$ edges and minimum degree at least $m$.

## Depends on

None. The discrete-time Markov graph process is defined explicitly by the transition probabilities above.

## Proof depends on

None.

## Sources

- A.-L. Barabási and R. Albert, ["Emergence of scaling in random networks"](https://doi.org/10.1126/science.286.5439.509), *Science* 286 (1999), no. 5439, 509–512.
- B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, ["The degree sequence of a scale-free random graph process"](https://doi.org/10.1002/rsa.1009), *Random Structures & Algorithms* 18 (2001), no. 3, 279–290, Section 2.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 8, Section 8.2.
