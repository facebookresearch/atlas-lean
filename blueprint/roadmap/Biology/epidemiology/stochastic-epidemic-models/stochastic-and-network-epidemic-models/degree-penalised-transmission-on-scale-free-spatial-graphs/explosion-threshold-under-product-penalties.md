# Explosion threshold under product penalties

This page asks when an infection reaches infinitely many vertices in finite time on scale-free percolation and on infinite geometric inhomogeneous random graphs. Here the time to cross an edge is an i.i.d. delay multiplied by the product of the two endpoint weights raised to a power $\mu > 0$.

**Model.** Vertices of an infinite spatial random graph sit either on $\mathbb{Z}^d$ (scale-free percolation, SFP) or at the points of a homogeneous Poisson process on $\mathbb{R}^d$ (infinite geometric inhomogeneous random graph, IGIRG), where $d \ge 1$ is an integer. Each vertex $v$ carries an i.i.d. weight $W_v \ge 1$ (its expected degree up to constants when $\alpha > 1$ and $\tau > 2$; for $\alpha \le 1$ or $\tau \le 2$ degrees are almost surely infinite) with power-law tail of exponent $\tau$, i.e. $\mathbb{P}(W \ge x) = \ell(x)x^{-(\tau-1)}$ with $\ell$ slowly varying. Given positions and weights, edges are present independently: on $\mathbb{Z}^d$ all pairs of orthogonally adjacent vertices are always joined, and every other pair $u,v$ is joined with probability $h(u-v, W_u, W_v)$; in IGIRG every pair $u,v$ is joined with probability $h(u-v, W_u, W_v)$. Here for a long-range parameter $\alpha \in (0,\infty]$

$$\underline{c}\Big(\ell'(w_1)\ell'(w_2) \wedge \big(w_1w_2/\|x\|^d\big)^\alpha\Big) \le h(x, w_1, w_2) \le \overline{c}\Big(1 \wedge \big(w_1w_2/\|x\|^d\big)^\alpha\Big)$$

with $\ell'(w) = \exp(-c_2(\log w)^\gamma)$, $\gamma \in (0,1)$, constants $\underline{c}, \overline{c}, c_2 > 0$, $\|\cdot\|$ the Euclidean norm and $\wedge$ the minimum. When $\alpha = \infty$ an indicator of $w_1w_2 \gtrsim \|x\|^d$ replaces the power: $\underline{c}\big(\ell'(w_1)\ell'(w_2) \wedge \mathbb{1}\{\underline{c}_1 w_1w_2 \ge \|x\|^d\}\big) \le h(x,w_1,w_2) \le \overline{c}\,\mathbb{1}\{\overline{c}_1 w_1w_2 \ge \|x\|^d\}$ for constants $\underline{c}_1, \overline{c}_1 > 0$. An infection crossing the directed edge $(u,v)$ takes time

$$C_{(u,v)} = L_e\, f(W_u, W_v),$$

where, for each edge $e$, $L_e$ is an i.i.d. copy of a random variable $L \ge 0$ with distribution function $F_L(t) = \mathbb{P}(L \le t)$, and $f$ is a penalty function that slows transmission through hubs (hubs cannot scale their contacts per unit time). The cost of a path is the sum of the costs of its directed edges. The explosion time $Y_f(0)$ of the origin (in IGIRG, conditioned on a vertex at $0$) is the infimum of times $t$ at which infinitely many vertices are reachable from $0$ within total cost $t$. The graph is $(f,L)$-explosive if $\mathbb{P}(Y_f(0) < \infty) > 0$ and $(f,L)$-conservative otherwise. Set

$$\beta^+ = \limsup_{t \to 0}\frac{\log F_L(t)}{\log t}, \qquad \beta^- = \liminf_{t \to 0}\frac{\log F_L(t)}{\log t}.$$

**Theorem.** Let $\tau \in (1,3)$ and $f(w_1, w_2) = (w_1w_2)^\mu$ with $\mu > 0$. For both IGIRG and SFP: (i) if $\alpha \le 1$, the graph is sideways explosive (some vertex has infinitely many incident edges of bounded cost) and explosion occurs almost surely; (ii) if $\alpha > 1$ and $\beta^+ < (3-\tau)/(2\mu)$, the graph is lengthwise explosive (there is an infinite path of finite cost); (iii) if $\alpha > 1$ and $\beta^- > (3-\tau)/(2\mu)$, the graph is conservative.

## Expansion

Without a penalty ($\mu = 0$), first passage percolation on these graphs explodes for essentially every edge-time law with support starting at $0$, which overstates how fast diseases spread on physical contact networks. With the penalty, explosion is governed by a race between hub weights and penalised edge costs. In the explosive regime one builds doubly-exponentially growing annuli around the source, each holding doubly-exponentially many "leader" vertices of doubly-exponential weight; a greedy path jumps between leaders, and the cost of a jump between weights $w$ and $w'$ is about $(ww')^\mu$ times the minimum of many independent $L$'s, which is summable exactly when $\mu\beta < (3-\tau)/2$. For conservativeness one rules out sideways explosion (finitely many cheap edges per vertex) and shows that lengthwise explosion, if possible at all, would happen arbitrarily fast, which a path-counting bound excludes.

## Sources

- Júlia Komjáthy, John Lapinskas, Johannes Lengler, "Stopping explosion by penalising transmission to hubs in scale-free spatial random graphs", arXiv:2004.01149 (2020): Theorem 3.6. <https://doi.org/10.48550/arXiv.2004.01149>
