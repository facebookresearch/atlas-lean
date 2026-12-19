# Error of a vertex-restricted approximation of a polygonal chain

Let $C = \langle p_1, \dots, p_n \rangle$ be a polygonal chain in the plane, with vertices $p_1, \dots, p_n$ and edges
$p_1 p_2, \dots, p_{n-1} p_n$. A chain $C' = \langle p_{i_1}, \dots, p_{i_k} \rangle$ with $i_1 = 1 < i_2 < \dots < i_k = n$ is an
*approximation* of $C$: its vertices are a subsequence of the vertices of $C$ that keeps both endpoints.

Let $d$ be a distance function on points of the plane, and for a point $p$ and a segment $e$ let $d(p, e) = \min_{q \in e} d(p, q)$.
The *error* of a shortcut $p_i p_j$, $i < j$, is

$$
\Delta(p_i p_j) = \max_{i \le k \le j} d(p_k, p_i p_j),
$$

and the error of the approximation $C'$ is $\Delta_C(C') = \max_{1 \le l < k} \Delta(p_{i_l} p_{i_{l+1}})$, the largest error of its edges;
the error is measured separately for each shortcut. For $\varepsilon \ge 0$, $C'$ is an *$\varepsilon$-approximation* of $C$ if
$\Delta_C(C') \le \varepsilon$. The *min-# problem* asks, given $C$ and $\varepsilon \ge 0$, for an $\varepsilon$-approximation of $C$ with the fewest
vertices.

Two metrics are used for $d$: the $L_1$ metric, $d(p, q) = \lvert p_x - q_x \rvert + \lvert p_y - q_y \rvert$, and the uniform (Chebyshev)
metric, $d(p, q) = \lvert p_y - q_y \rvert$ if $p_x = q_x$ and $d(p, q) = \infty$ otherwise, under which $d(p, e)$ is the vertical
distance from $p$ to $e$ when the $x$-projections of $p$ and $e$ meet, and $\infty$ otherwise.

## Sources

- P. K. Agarwal and K. R. Varadarajan, "Efficient algorithms for approximating polygonal chains", *Discrete Comput. Geom.* 23 (2000), 273–291, <https://doi.org/10.1007/s004549910018>, read in the authors' copy <https://users.cs.duke.edu/~pankaj/publications/papers/curve-simpl.pdf>: Sec. 1, pp. 273–274 (approximations, the error of a segment and of an approximation, and the min-# problem), and
  Sec. 1.2, pp. 275–276 (the $L_1$ and uniform metrics).
