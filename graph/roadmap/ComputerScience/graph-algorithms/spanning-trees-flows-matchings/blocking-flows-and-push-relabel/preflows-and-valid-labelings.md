# Preflows, valid labelings, push and relabel

Let $n \in \mathbb{N}$ and let the vertex set be $V = \{0, 1, \dots, n - 1\}$. Fix a capacity matrix $c : V \times V \to \mathbb{N}$, a source $s \in V$, a sink $t \in V$, an arc matrix $f : V \times V \to \mathbb{Z}$ and a height function $h : V \to \mathbb{N}$. The **excess** of a vertex $v$ is its total inflow minus its total outflow, $e_f(v) = \sum_{u \in V} f(u, v) - \sum_{w \in V} f(v, w)$, so a diagonal entry $f(v, v)$ cancels out. The **residual capacity** of an ordered pair is $r_f(u, v) = c(u, v) - f(u, v) + f(v, u)$, computed in $\mathbb{Z}$, and $u \to v$ is a **residual arc** when $r_f(u, v) > 0$. The case $u = v$ is allowed: a self-loop $u \to u$ is residual exactly when $c(u, u) > 0$.

- $f$ is a **preflow** when $0 \le f(u, v) \le c(u, v)$ for all $u, v \in V$ and $e_f(v) \ge 0$ for every $v \ne s$, the sink included.
- $h$ is a **valid labeling** for $f$ when $h(s) = n$, $h(t) = 0$ and $h(u) \le h(v) + 1$ for every residual arc $u \to v$. No preflow condition is part of this notion. When $s = t$ there is no valid labeling.
- A vertex $u$ is **active** when $u \ne s$, $u \ne t$ and $e_f(u) > 0$.

A **move** is either a push $(u, v, d, b, g)$, made of two vertices $u, v$, an amount $d \in \mathbb{Z}$, a flag $b \in \{\mathrm{true}, \mathrm{false}\}$ and a new arc matrix $g : V \times V \to \mathbb{Z}$, or a relabel $(u, k)$, made of a vertex $u$ and a new height function $k : V \to \mathbb{N}$. A move is **legal** for $c, s, t, f, h$ when $f$ is a preflow, $h$ is a valid labeling for $f$, the move's vertex $u$ is active, and the following hold.

- **Push** $(u, v, d, b, g)$: $u \to v$ is a residual arc with $h(u) = h(v) + 1$; the amount is $d = \min(e_f(u), r_f(u, v))$; the flag $b$ is true exactly when $d = r_f(u, v)$, and the push is then called **saturating**. With $m = \min(d, f(v, u))$, the new matrix has $g(v, u) = f(v, u) - m$ and $g(u, v) = f(u, v) + (d - m)$, and agrees with $f$ on every other pair. So a push first cancels flow on the reverse entry and adds the rest to the forward entry; the heights are unchanged, and a self-loop never carries a push.
- **Relabel** $(u, k)$: no residual arc $u \to v$ has $h(u) = h(v) + 1$; $k(v) = h(v)$ for every $v \ne u$; and some residual arc $u \to v$ has $k(u) = h(v) + 1$ and $h(v) \le h(w)$ for every residual arc $u \to w$. That is, $k(u) = 1 + \min\{h(w) : u \to w \text{ residual}\}$, where a residual self-loop at $u$ puts the old height $h(u)$ into the minimum, and no relabel at $u$ is legal when $u$ has no outgoing residual arc. The arc matrix is unchanged.

## Sources

- A. V. Goldberg and R. E. Tarjan, "A New Approach to the Maximum-Flow Problem", Journal of the ACM 35(4), 1988.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms", 3rd ed., MIT Press, 2009.
