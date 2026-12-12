# Zalka: Grover's algorithm is exactly optimal

Zalka proved that, up to the first maximum of Grover's success probability, no quantum algorithm with $T$ oracle queries finds a uniquely marked item among $N$ with larger average success probability than $T$ iterations of Grover's algorithm; exact search therefore needs about $\frac{\pi}{4}\sqrt{N}$ queries.

**Theorem (Zalka, 1999).** Let $N \ge 2$, let $\theta = \arcsin(1/\sqrt{N}) \in (0, \pi/4]$, and for $w \in \{1, \dots, N\}$ let $f_w$ be the function on $\{1, \dots, N\}$ with $f_w(x) = 1$ exactly when $x = w$. A $T$-query algorithm is a sequence of fixed unitaries $U_0, \dots, U_T$ on a finite-dimensional space containing a query register with basis $\{|x\rangle : 1 \le x \le N\}$, interleaved with $T$ oracle calls, followed by a measurement whose outcome is a guess in $\{1, \dots, N\}$. The oracle $O_w$ for $f_w$ is a unitary that acts as the identity on every basis state whose query register differs from $w$; for example the phase oracle $|x\rangle|z\rangle \mapsto (-1)^{f_w(x)}|x\rangle|z\rangle$ or the bit oracle $|x\rangle|b\rangle|z\rangle \mapsto |x\rangle|b \oplus f_w(x)\rangle|z\rangle$. If $T \ge 0$ is an integer with $(2T + 1)\theta \le \pi/2$, then every $T$-query algorithm satisfies

$$
\frac{1}{N} \sum_{w=1}^{N} \Pr[\text{the algorithm with oracle } O_w \text{ outputs } w] \le \sin^2\bigl((2T + 1)\theta\bigr).
$$

When $O_w$ is the standard phase oracle $|x\rangle|z\rangle \mapsto (-1)^{f_w(x)}|x\rangle|z\rangle$ (or equivalently the standard bit oracle with phase kickback), Grover's algorithm with $T$ iterations attains this upper bound for every $w$. Consequently, any algorithm using such an oracle family that outputs the marked item with certainty for every $w$ needs $T \ge \frac{\pi}{4\theta} - \frac12$ queries; since $\theta = 1/\sqrt{N} + O(N^{-3/2})$, this is $T \ge \frac{\pi}{4}\sqrt{N}\,(1 - o(1))$ as $N \to \infty$.

The hypothesis $(2T + 1)\theta \le \pi/2$ cannot be dropped. For $N = 2$ it allows only $T = 0$; with $T = 1$ a single bit-oracle query at item $1$ identifies the marked item with certainty, while $\sin^2(3\theta) = 1/2$.

## Expansion

Let $\phi_t$ be the state just before the $(t+1)$-st query when the oracle is replaced by the identity (the empty oracle), and $\phi^w_t$ the corresponding state with oracle $O_w$; let $P_w$ project onto the states whose query register is $w$. Since $O_w$ differs from the identity only on the range of $P_w$, one has $\|(O_w - I)\phi\| \le 2\|P_w \phi\|$, and the hybrid argument gives $\sum_w \|\phi^w_T - \phi_T\|^2 \le 4T^2$ because $\sum_w \|P_w \phi_t\|^2 = 1$ for each $t$. Zalka refines this in two ways. First, writing $\phi_T - \phi^w_T$ as a telescoping sum of $T$ differences of unit vectors, the sum of squared step lengths with fixed endpoints is minimized by evenly spaced vectors along a planar arc, which replaces the bound by $f(4T\sum_t \|P_w\phi_t\|^2)$ for an explicit increasing function $f$. Second, $f$ is concave in the relevant range, so Jensen's inequality bounds the average over $w$. A separate inequality bounds the average success probability in terms of $\sum_w \|\phi^w_T - \phi_T\|^2$. Grover's algorithm saturates every step, and the monotonicity used holds exactly while $T$ stays below the first maximum of $\sin^2((2T + 1)\theta)$, which is the stated range. Measurements during the computation can be deferred without changing the number of queries.

Key unstated prerequisites needed before this node is ready for formalization:

- The hybrid argument comparing runs with oracle $O_w$ and with the empty oracle, and the summed bound $4T^2$.
- The minimal total squared length of a chain of unit vectors with fixed endpoints (evenly spaced points on a great circle).
- Concavity and monotonicity of Zalka's improvement function $f$ below the first maximum, and the success-probability inequality in terms of the summed distances.
- The exact success probability $\sin^2((2T + 1)\theta)$ of Grover's algorithm.

## Depends on

- [Lower bound for quantum search (BBBV)](mul-card-le-of-forall-success.md)
- [Exact success probability of Grover search](../grover-s-algorithm/marked-probability-grover-iterate-unifor.md)

## Proof depends on

- [Lower bound for quantum search (BBBV)](mul-card-le-of-forall-success.md)
- [Exact success probability of Grover search](../grover-s-algorithm/marked-probability-grover-iterate-unifor.md)
- [Hybrid argument](norm-query-run-sub-query-run-le.md)

## Sources

- C. Zalka, “Grover’s quantum searching algorithm is optimal”, *Physical Review A* 60(4) (1999), 2746–2751, [doi:10.1103/physreva.60.2746](https://doi.org/10.1103/physreva.60.2746) (Section 1, equation (6) for Grover's success probability; Section 2, inequalities (7) and (8); Section 3, the refinement (17)–(22) valid below the first maximum of the success probability).
