# Strictly positive weights from a Hamiltonian path

Let $V$ be a finite set of oscillators and $E$ a finite set of edges, where each edge $e$ runs from an oscillator $\mathrm{tail}(e)$ to an oscillator $\mathrm{head}(e)$; loops and parallel edges are allowed. Let $B \in \mathbb R^{V \times E}$ be the [incidence matrix](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/oriented-incidence.md) of the network, with $+1$ at the head and $-1$ at the tail of each edge, and a zero column for a loop; write $B_{:,e}$ for the column of $e$. Let $x \in \mathbb R^E$, such as the phase differences on the edges, let $D(x) = \mathrm{diag}(\sin x_e)$ be its [sine matrix](../../coupled-oscillators/phase-sine-matrix.md), and let $\bar B = B\,\mathrm{diag}(\mathrm{sign}(\sin x_e))$ be the [sign-adjusted matrix](../../coupled-oscillators/signed-incidence-matrix.md), whose column of $e$ is $\mathrm{sign}(\sin x_e)\,B_{:,e}$, with $\mathrm{sign}(0) = 0$.

Suppose that the graph with incidence matrix $\bar B$, where an arc runs from the $-1$ entry of its column to the $+1$ entry, contains a [directed Hamiltonian path](../../coupled-oscillators/is-incidence-hamiltonian-path.md) $v_0 \to v_1 \to \dots \to v_k$ through $e_1, \dots, e_k \in E$: the list $v_0, \dots, v_k$ contains every oscillator exactly once, and for $1 \le i \le k$ the column of $e_i$ in $\bar B$ is $+1$ at $v_i$, $-1$ at $v_{i-1}$ and $0$ elsewhere. Let $\omega \in \mathbb R^V$ be natural frequencies with [centered natural frequencies](../../coupled-oscillators/centered-frequencies.md) $\tilde\omega_v = \omega_v - \frac{1}{|V|}\sum_{u \in V}\omega_u$, and suppose that

$$\tilde\omega^{\top}B_{:,e_i}\,\sin x_{e_i} > 0 \qquad \text{for } 1 \le i \le k.$$

Then there are weights $\delta \in \mathbb R^E$ with $\delta_e > 0$ for every edge $e \in E$, on the path or not, such that

$$B\,D(x)\,\delta = \tilde\omega.$$

By [The Hamiltonian path condition is an ordering of the frequencies](the-hamiltonian-path-condition-is-an-ordering-of-the-frequencies.md), the condition on $e_1, \dots, e_k$ says that the natural frequencies increase along the path: $\omega_{v_{i-1}} < \omega_{v_i}$ for $1 \le i \le k$.

## Sources

- T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive networks", conditions (ii.a)–(ii.b), and Methods, "Existence of a strictly positive solution to Problem 5", <https://doi.org/10.1038/s41467-022-31733-2>, PMCID PMC9372149, for the oriented incidence matrix of an undirected graph.
