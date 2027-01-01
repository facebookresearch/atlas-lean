# Imase–Waxman: the online Steiner tree problem

Imase and Waxman showed that for the online Steiner tree problem, where $k$ terminals of a connected weighted graph arrive one by one and must be connected immediately, the greedy algorithm is $O(\log k)$-competitive and every deterministic online algorithm has competitive ratio $\Omega(\log k)$.

**Theorem (Imase–Waxman, 1991).** Let $G$ be a finite connected undirected graph with nonnegative edge lengths, and let $d$ be its shortest-path distance (a pseudometric: distinct vertices may be at distance $0$). Terminals $t_1, t_2, \dots, t_k$, $k \ge 1$, arrive one at a time; when $t_i$ arrives the algorithm must irrevocably buy edges so that the bought edges connect $\{t_1, \dots, t_i\}$ (for $i = 1$ nothing needs to be bought). Let $\mathrm{ST}$ be the minimum total length of a connected subgraph containing all $k$ terminals. The greedy algorithm, which on the arrival of $t_i$ ($i \ge 2$) buys a shortest path from $t_i$ to the nearest earlier terminal, has total cost

$$
\mathrm{GREEDY} \le 2\,(H_k - 1)\,\mathrm{ST} \le 2 \ln k \cdot \mathrm{ST}, \qquad H_k = \sum_{i=1}^{k} \tfrac{1}{i},
$$

which is $0$ when $k = 1$. Conversely, there is an absolute constant $c > 0$ such that for every deterministic online algorithm and every $k \ge 2$ there is an instance with $k$ terminals on which the algorithm's cost is at least $c \log_2 k$ times $\mathrm{ST}$.

## Expansion

For the upper bound let $g_i = d(t_i, \{t_1, \dots, t_{i-1}\})$ be the distance of $t_i$ to the earlier terminals ($i \ge 2$), an upper bound on the additional purchase cost of $t_i$, and order these $k - 1$ distances as $g_{(1)} \ge g_{(2)} \ge \cdots \ge g_{(k-1)}$. If $g_{(j)}=0$ the corresponding bound is immediate; otherwise fix $j$ with $g_{(j)}>0$ and let $P$ consist of $t_1$ and the $j$ terminals with the $j$ largest values $g_i$. Any two points of $P$ are at distance at least $g_{(j)}$: the later-arriving one is at distance at least $g_{(j)}$ from all earlier terminals. Doubling an optimal Steiner tree for all terminals gives a closed walk of length $2\,\mathrm{ST}$ through $P$, and shortcutting it (triangle inequality for $d$) gives a tour through the $j + 1 \ge 2$ points of $P$ of length at most $2\,\mathrm{ST}$; each of its $j + 1$ edges has length at least $g_{(j)}$. Hence $g_{(j)} \le 2\,\mathrm{ST}/(j + 1)$, and summing over $j = 1, \dots, k-1$ gives $2(H_k - 1)\,\mathrm{ST}$. The lower bound is an adversary on recursively built diamond graphs: the adversary requests terminals on the branch that the algorithm has not yet connected, forcing it to pay for a new branch at each of $\Omega(\log k)$ levels while an optimal tree pays for only one branch per level.

Key unstated prerequisites needed before this node is ready for formalization:

- Steiner trees in graphs with nonnegative edge lengths, the shortest-path pseudometric and its triangle inequality.
- Doubling a tree into a closed walk and shortcutting it to a tour of length at most twice the tree length.
- The harmonic-number estimate $H_k - 1 \le \ln k$.
- For deterministic algorithms, adaptive choice of terminals is equivalent to fixing the sequence in advance; the recursive diamond-graph construction.

## Depends on

- [The STEINER TREE decision problem](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/spanning-trees-steiner-trees-and-network-design/steiner-tree/steiner-tree-dec.md)

## Proof depends on

- [The STEINER TREE decision problem](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/spanning-trees-steiner-trees-and-network-design/steiner-tree/steiner-tree-dec.md)
- [Adaptive and oblivious adversaries coincide for deterministic strategies](adaptive-equals-oblivious-for-deterministic-strategies.md)

## Sources

- M. Imase and B. M. Waxman, “Dynamic Steiner Tree Problem”, *SIAM Journal on Discrete Mathematics* 4(3) (1991), 369–384, [doi:10.1137/0404033](https://doi.org/10.1137/0404033) (the $O(\log k)$ upper bound for the greedy algorithm and the $\Omega(\log k)$ lower bound for deterministic online algorithms, as stated in the abstract; the explicit constant $2(H_k - 1)$ follows from the sorted-cost argument given in the Expansion).
