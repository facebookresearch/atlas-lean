# Giakkoupis: push–pull spreads a rumor in O(log n / φ) rounds on graphs of conductance φ

On every connected n-vertex graph of conductance φ, push–pull informs all vertices from any start vertex in O(φ⁻¹ log n) rounds with high probability; for φ ≤ 1/6, two joined stars of conductance Θ(φ) show that this high-probability deadline is tight up to a constant factor.

**Theorem (Giakkoupis, 2011).** Let $G = (V, E)$ be a connected undirected graph with $n = |V| \ge 2$ vertices, write $d(v)$ for the degree of $v$, $\mathrm{vol}(S) = \sum_{v \in S} d(v)$ for $S \subseteq V$, and $\mathrm{cut}(S, V \setminus S)$ for the set of edges with exactly one endpoint in $S$. The *conductance* of $G$ is

$$
\phi = \min_{\emptyset \ne S \subseteq V,\ \mathrm{vol}(S) \le |E|} \frac{|\mathrm{cut}(S, V \setminus S)|}{\mathrm{vol}(S)},
$$

so that $0 < \phi \le 1$. In the PUSH-PULL algorithm a start vertex knows a rumor in round $0$, and in every round $1, 2, \dots$ every vertex chooses a neighbour uniformly at random, independently of all other choices; an informed vertex transmits the rumor to the chosen neighbour, and an uninformed vertex receives the rumor if the chosen neighbour was informed before the round. The *broadcast time* is the number of rounds until all vertices are informed. "With high probability" means with probability $1 - O(n^{-c})$ for an arbitrary constant $c > 0$, the constants in the bounds depending on $c$.

1. (Upper bound.) For every such graph and every start vertex, the broadcast time of PUSH-PULL is $O(\phi^{-1} \log n)$ with high probability.
2. (Tightness of the high-probability deadline.) Let $\phi = \phi(n)$ be any function with $2/(n+2) \le \phi(n) \le 1/6$, for instance a fixed constant. For $n \ge 10$ let $G_n$ consist of two stars, with $\lceil \phi^{-1} \rceil$ and $n - \lceil \phi^{-1} \rceil$ vertices, whose centres are joined by an edge; $G_n$ has conductance $\Theta(\phi)$. Then for every start vertex and every constant $c > 0$, the broadcast time $T$ of PUSH-PULL on $G_n$ satisfies $\Pr[T > c\, \phi^{-1} \ln n] \ge n^{-6c}$. Consequently any deadline $\tau$ with $\Pr[T > \tau] \le n^{-C}$ must satisfy $\tau \ge (C/6)\, \phi^{-1} \ln n$, so the $O(\phi^{-1} \log n)$ deadline of part 1, for failure probability $n^{-C}$, is tight up to a constant factor depending on $C$.

Part 2 concerns deadlines for prescribed small failure probabilities; it does not say that the realized broadcast time is $\Omega(\phi^{-1} \log n)$ with high probability, and that stronger reading is false: on $G_n$ started at a centre, the rumor crosses the central edge after a geometric number of rounds with success probability $\Theta(\phi)$, and one more round informs all leaves, so for every fixed $c > 0$, $\Pr[T > c\, \phi^{-1} \ln n] = n^{-\Theta(c)} \to 0$, and for every function $\omega(n) \to \infty$, $T \le \omega(n)\, \phi^{-1}$ with probability tending to $1$.

## Expansion

The proof analyses PUSH and PULL separately and joins them at a vertex $v_{\max}$ of maximum degree $\Delta$. For PULL from an arbitrary set $S_0$ of informed vertices, the run is split into three phases, until the informed volume reaches $\Delta$, until it exceeds $|E|$, and until every vertex is informed; since at least $\phi \, \mathrm{vol}(S_0)$ edges join informed to uninformed vertices in every round of the first two phases, a martingale estimate on the volume informed through a fixed set of such edges shows that $O(1/\phi)$ rounds suffice to double the informed volume (or halve the uninformed volume) with probability at least $1/2$, giving $O(\phi^{-1} \log n + \Delta / \lceil \phi \, \mathrm{vol}(S_0) \rceil)$ rounds with high probability. Started at $v_{\max}$, this is $O(\phi^{-1} \log n)$. A symmetry lemma between PUSH and PULL then shows that PUSH carries the rumor from any start vertex to $v_{\max}$ within $O(\phi^{-1} \log n)$ rounds, and PUSH-PULL does at least as well as each, which proves part 1. For part 2, on $G_n$ the small centre $a$ has degree $\lceil \phi^{-1} \rceil \ge \phi^{-1}$ and, for $n \ge 10$, the large centre $b$ has degree $n - \lceil \phi^{-1} \rceil \ge 1/(2\phi)$, using $\phi \ge 2/(n+2)$. Not all vertices are informed before the rumor crosses the edge $ab$, whatever the start vertex, and it crosses in a round only if $a$ chooses $b$ or $b$ chooses $a$, which happens with probability at most $\phi + 2\phi = 3\phi \le 1/2$, independently of the past. Hence $\Pr[T > m] \ge (1 - 3\phi)^m \ge e^{-6\phi m}$, using $1 - x \ge e^{-2x}$ for $x \le 1/2$, and $m = c\, \phi^{-1} \ln n$ gives $n^{-6c}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Volumes, cuts and the conductance of a connected graph, including the observation $|\mathrm{cut}(S, V \setminus S)| \ge \lceil \phi \cdot \min\{\mathrm{vol}(S), \mathrm{vol}(V \setminus S)\} \rceil$.
- The PUSH, PULL and PUSH-PULL processes as Markov chains on the set of informed vertices, with the coupling that makes PUSH-PULL dominate PUSH and PULL.
- The symmetry lemma relating the time for PUSH to carry a rumor from $u$ to $v$ and the time for PULL to carry it from $v$ to $u$.
- A martingale concentration bound for the informed volume gained per round.

## Depends on

- [Cut conductance, phi-expanders and degree-preserving induced subgraphs](../../../../GraphTheory/graph-families-and-operations/expander-decomposition-and-pruning/conductance-and-phi-expanders.md)

## Proof depends on

- [Cut conductance, phi-expanders and degree-preserving induced subgraphs](../../../../GraphTheory/graph-families-and-operations/expander-decomposition-and-pruning/conductance-and-phi-expanders.md)

## Sources

- George Giakkoupis, "Tight bounds for rumor spreading in graphs of a given conductance", 28th International Symposium on Theoretical Aspects of Computer Science (STACS 2011), Leibniz International Proceedings in Informatics 9 (2011), 57–68, [https://doi.org/10.4230/LIPIcs.STACS.2011.57](https://doi.org/10.4230/LIPIcs.STACS.2011.57) (Theorem 1 for part 1 and Lemma 15 for part 2; definitions in Section 2).
