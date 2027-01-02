# Aspnes–Azar–Fiat–Plotkin–Waarts: online routing and load balancing with exponential weights

Aspnes, Azar, Fiat, Plotkin and Waarts introduced exponential-weight assignment, giving $O(\log n)$-competitive online algorithms for load balancing on $n$ unrelated machines and for congestion in online routing of permanent virtual circuits, and constant-competitive load balancing on related machines.

**Theorem (Aspnes–Azar–Fiat–Plotkin–Waarts, 1997).** Inputs are finite nonempty sequences; for an online algorithm $A$ and input $\sigma$ let $A(\sigma)$ be its cost and $\mathrm{OPT}(\sigma) > 0$ the optimal offline cost. There is an absolute constant $C$ such that:

(a) In *online load balancing on $n \ge 1$ unrelated machines*, each arriving job $j$ reveals a load vector $(p_{1j}, \dots, p_{nj}) \in (0, \infty]^n$ with at least one finite entry and must be assigned irrevocably to a machine $i$ with $p_{ij} \lt \infty$; the cost is the maximum machine load $\max_i \sum_{j \to i} p_{ij}$. There is a deterministic online algorithm with $A(\sigma) \le C \log_2(n + 1) \cdot \mathrm{OPT}(\sigma)$ for every input.

(b) In *online routing of permanent virtual circuits* in a simple directed graph with $n \ge 2$ vertices and positive edge capacities $u(e)$, each request is a pair of distinct source and sink vertices joined by a directed path in the graph, together with a demand $r \gt 0$, and must be routed irrevocably along a directed path on arrival; circuits never depart. The cost is the maximum relative edge load $\max_e \ell(e)/u(e)$, where $\ell(e)$ is the total demand routed through $e$. There is a deterministic online algorithm with $A(\sigma) \le C \log_2(n + 1) \cdot \mathrm{OPT}(\sigma)$.

(c) On *related machines* (speeds $s_i > 0$ and $p_{ij} = p_j / s_i$), there is a deterministic online algorithm with $A(\sigma) \le C \cdot \mathrm{OPT}(\sigma)$.

The bound in (a) is best possible up to the constant $C$: restricted assignment, where $p_{ij} \in \{p_j, \infty\}$, is a special case of (a), and for it every deterministic online algorithm has competitive ratio at least $\lceil \log_2(n+1) \rceil$ (Azar, Naor and Rom).

## Expansion

Assume first a value $\Lambda \ge \mathrm{OPT}(\sigma)$ is known. The algorithm assigns each job to the machine (or routes each request along the path) minimizing the increase of the potential $\Phi = \sum_i a^{\ell_i/\Lambda}$ (in routing, $\sum_e a^{\ell(e)/(\Lambda u(e))}$) for a suitable constant $a > 1$, where $\ell$ denotes current loads. Comparing each step with the machine $i^\ast$ (path) that the optimal assignment uses for the same job, and using $p_{i^\ast j} \le \mathrm{OPT} \le \Lambda$ and convexity of $x \mapsto a^x$, the increase of $\Phi$ caused by the algorithm is bounded by a constant multiple of the increase that the optimal assignment would cause on the algorithm's current loads; summing over the jobs shows $\Phi \le c' n$ (respectively $c'$ times the number of edges, which is at most $n^2$), hence every load is $O(\Lambda \log(n+1))$. When $\mathrm{OPT}$ is unknown, the algorithm guesses $\Lambda$, starting from the smallest possible value for the first job and doubling it whenever the guarantee would be violated; the work done in earlier phases forms a geometric series, so only a constant factor is lost. For related machines the algorithm assigns each job to the slowest machine whose load stays below a constant times $\Lambda$, again with doubling.

Key unstated prerequisites needed before this node is ready for formalization:

- Online load balancing on identical, related and unrelated machines, and the virtual-circuit routing model with permanent circuits.
- Exponential potential functions and the comparison of the online greedy choice with a fixed offline assignment.
- The doubling technique for an unknown optimum, losing a constant factor.
- The deterministic lower bound $\lceil \log_2(n+1) \rceil$ for restricted assignment (for the optimality clause).

## Depends on

- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Azar–Naor–Rom: online load balancing with restricted assignment](azar-naor-rom-restricted-assignment.md)

## Proof depends on

- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Azar–Naor–Rom: online load balancing with restricted assignment](azar-naor-rom-restricted-assignment.md)

## Sources

- J. Aspnes, Y. Azar, A. Fiat, S. Plotkin and O. Waarts, “On-line routing of virtual circuits with applications to load balancing and machine scheduling”, *Journal of the ACM* 44(3) (1997), 486–504, [doi:10.1145/258128.258201](https://doi.org/10.1145/258128.258201) (main results as stated in the abstract and introduction).
- Y. Azar, J. Naor and R. Rom, “The Competitiveness of On-Line Assignments”, *Journal of Algorithms* 18(2) (1995), 221–237, [doi:10.1006/jagm.1995.1008](https://doi.org/10.1006/jagm.1995.1008) (Theorem 3.2 in the authors' version: the deterministic lower bound used in the optimality clause).
