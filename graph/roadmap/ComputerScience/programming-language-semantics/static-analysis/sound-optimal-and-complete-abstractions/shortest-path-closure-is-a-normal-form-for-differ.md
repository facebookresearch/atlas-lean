# Shortest-path closure is a normal form for difference-bound matrices

With the notation of [difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md), let $I$ be $\mathbb{Z}$, $\mathbb{Q}$ or $\mathbb{R}$, and let $m$ be a DBM over $N \ge 0$ variables with entries in $I \cup \{+\infty\}$ such that $D(m) \ne \emptyset$. Then every cycle of $G(m)$ has weight at least $0$. The *closure* $m^*$ of $m$ has $m^*_{ii} = 0$ and, for $i \ne j$, $m^*_{ij}$ equal to the least weight of a path from $v_i$ to $v_j$ in $G(m)$ if such a path exists, and $+\infty$ otherwise.

1. **Local characterization.** $m = m^*$ if and only if $m_{ij} \le m_{ik} + m_{kj}$ for all $i, j, k$ and $m_{ii} = 0$ for all $i$.
2. **Saturation.** For all $i, j$ with $m^*_{ij} \ne +\infty$ there is $s \in D(m)$ with $s_j - s_i = m^*_{ij}$.
3. **Normal form.** $D(m^*) = D(m)$, and $m^*_{ij} \le b_{ij}$ for all $i, j$ and every DBM $b$ with $D(b) = D(m)$.
4. **Closure algorithm.** For $I = \mathbb{Z}$ and $I = \mathbb{Q}$, $m^* = m_N$, where $m_0 = m$ and $m_{k+1} = C_k(m_k)$ for $0 \le k < N$, with $[C_k(b)]_{ii} = 0$ and $[C_k(b)]_{ij} = \min(b_{ij}, b_{ik} + b_{kj})$ for $i \ne j$.

## Sources

- A. Miné, "The octagon abstract domain", *Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001)*, IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836, author copy <https://arxiv.org/abs/cs/0703084>: Section V.B, the definition of the closure $m^*$, Theorem 3 (local definition, saturation and normal form) and the closure algorithm of Figure 7.
