# Greedy view selection achieves at least (e − 1)/e of the optimal benefit

When the whole cube is too large to materialize, one chooses $k$ views besides the top view. Harinarayan, Rajaraman and Ullman's greedy algorithm adds, $k$ times, the view that most reduces total query cost; whatever the lattice, its benefit is at least $1 - 1/e \approx 63\%$ of the best possible.

**Setting.** Let $(L, \preceq)$ be a finite partial order with top element $\top$ and sizes $C : L \to \mathbb{R}_{\ge 0}$, with $c_S$ as in the linear cost model, and $\tau(S) = \sum_{w \in L} c_S(w)$ for $\top \in S$. The *benefit* of $v$ relative to $S$ is

$$
B(v, S) = \sum_{w \preceq v} \max\bigl(0,\ c_S(w) - C(v)\bigr) = \tau(S) - \tau(S \cup \{v\}),
$$

and the benefit of a set $V\subseteq L\setminus\{\top\}$ is $f(V)=\tau(\{\top\})-\tau(\{\top\}\cup V)$. The budget counts additional views, not bytes. Total cost is average cost times $|L|$, so either objective gives the same greedy choices and approximation factor.

**Algorithm.** Initialize $S_0 = \{\top\}$. For $i = 0, \ldots, k - 1$, select a view $v_i \in L \setminus S_i$ maximizing $B(v_i, S_i)$ and set $S_{i+1} = S_i \cup \{v_i\}$. Return $S_k \setminus \{\top\}$.

**Theorem.** In the finite view poset above, let $1\le k\le |L|-1$. Write $B_{\mathrm{greedy}}=f(S_k\setminus\{\top\})$, and let $B_{\mathrm{opt}}$ be the maximum of $f(W)$ over all $k$-element subsets $W\subseteq L\setminus\{\top\}$. Then

$$
B_{\mathrm{greedy}} \ \ge\ \Bigl(1 - \bigl(\tfrac{k-1}{k}\bigr)^{k}\Bigr) B_{\mathrm{opt}} \ \ge\ \Bigl(1 - \frac{1}{e}\Bigr) B_{\mathrm{opt}} .
$$

**Example (three choices).** In the source's Figure 7, write $x:y,z$ when $x$ immediately covers $y,z$. The edges are $a:b,c$; $b:d,e$; $c:e,f$; $d:g$; $e:g,h$; $f:h$. The row counts in order $a,\ldots,h$ are $100,50,75,20,30,40,1,10$. Initially only $a$ is materialized, so the eight queries cost $800$ in total. Choosing $b$ saves $50$ on each of $b,d,e,g,h$, a gain of $250$. The next choice is $f$, not $e$: $f$ saves $60$ on itself and $10$ on $h$, whereas $e$ now saves only $20$ each on $e,g,h$. The third choice is $d$ with gain $60$. The final total is $800-250-70-60=420$. Keeping the initial benefit scores instead of updating them after each choice does not implement this algorithm.

## Depends on

- [The lattice of cube views and the linear cost model](cube-view-lattice-and-linear-cost-model.md)

## Proof depends on

- [The lattice of cube views and the linear cost model](cube-view-lattice-and-linear-cost-model.md)

## Sources

- Venky Harinarayan, Anand Rajaraman and Jeffrey D. Ullman, "Implementing Data Cubes Efficiently", in *Proceedings of the 1996 ACM SIGMOD International Conference on Management of Data*, pp. 205–216, [source text](https://doi.org/10.1145/233269.233333): Section 4.1, "The Greedy Algorithm" (benefit $B(v, S)$, the algorithm of Fig. 6, and the worked example of Fig. 7), pp. 211–212; Section 4.3, "A Performance Guarantee for the Greedy Algorithm": the bound $B_{\mathrm{greedy}}/B_{\mathrm{opt}} \ge 1 - ((k-1)/k)^k$, the $k = 2$ value $3/4$, the limit $(e-1)/e$, and Theorem 4.1 (ratio at least $1 - 1/e$ for every lattice, with proof deferred to the full version), pp. 213–214.
