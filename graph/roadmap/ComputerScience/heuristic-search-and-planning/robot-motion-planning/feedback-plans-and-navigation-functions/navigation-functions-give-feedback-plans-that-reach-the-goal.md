# Navigation functions give feedback plans that reach the goal

In a finite deterministic planning problem, a greedy feedback plan for a feasible navigation function reaches the goal from every state that can reach it, within one action fewer than the number of states, and the navigation function strictly decreases along the way.

Let $X$ be a finite set of states, $A(x)$ a set of actions at each state $x$, $\mathrm{step}(x, a) \in X$ the state after action $a \in A(x)$, and $G \subseteq X$ the goal set. A state $x$ is [goal-reachable](goal-reachable.md) if some finite sequence of actions leads from $x$ into $G$. Let $V$ be a linearly ordered set with a greatest element $\top$ and an element $0$. A function $\varphi : X \to V$ is a [feasible navigation function](feasible.md) if

- $\varphi(x) = 0$ for every $x \in G$;
- $\varphi(x) = \top$ exactly when $x$ is not goal-reachable;
- for every goal-reachable $x \notin G$, some action $a \in A(x)$ gives $\varphi(\mathrm{step}(x, a)) < \varphi(x)$.

A feedback plan $\pi$, choosing an action $\pi(x) \in A(x)$ at each state, is [greedy](greedy.md) for $\varphi$ if $\varphi(\mathrm{step}(x, \pi(x))) \le \varphi(\mathrm{step}(x, a))$ for every state $x$ and every $a \in A(x)$. Write $x_0 = x$ and $x_{k+1} = \mathrm{step}(x_k, \pi(x_k))$ for the [run](run.md) of $\pi$ from $x$.

If $\varphi$ is feasible, $\pi$ is greedy for $\varphi$ and $x$ is goal-reachable, then there is an $n \le |X| - 1$ at which the run [first hits the goal with strict descent](descending-first-hit.md): $x_n \in G$, $x_k \notin G$ for all $k < n$, and $\varphi(x_{k+1}) < \varphi(x_k)$ for all $k < n$.

## Proof sketch

Along the greedy run, suppose $x_k \notin G$ and $x_k$ is goal-reachable. Feasibility gives an action $a$ with $\varphi(\mathrm{step}(x_k, a)) < \varphi(x_k)$, and greediness gives $\varphi(x_{k+1}) \le \varphi(\mathrm{step}(x_k, a))$. So $\varphi(x_{k+1}) < \varphi(x_k) \le \top$, and $x_{k+1}$ is again goal-reachable because $\varphi(x_{k+1}) \ne \top$. The values strictly decrease until the run enters $G$, so no state repeats before then, and since $X$ is finite the run enters $G$ within $|X| - 1$ steps.

## Remarks

Related statements are on pages of their own:

- [a step bound by an integer navigation function](first-hit-le-rank.md): if $\varphi$ takes values in $\{0, 1, 2, \dots\} \cup \{\infty\}$ and $\varphi(x) = r$ is finite, the greedy run from $x$ first hits the goal within $r$ steps;
- [the shortest number of steps to the goal is a feasible navigation function](distance-feasible.md), also [with values in $[0, \infty]$](distance-feasible-ennreal.md);
- [a greedy feedback plan exists](exists-greedy.md) when every $A(x)$ is finite and nonempty.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, <http://lavalle.pl/planning/>, Section 8.2.2, feedback plans as navigation functions: the local operator (8.4), the definition of a feasible navigation function by its three conditions, and the remark that the cost-to-go of a backward Dijkstra or wavefront computation is a navigation function (pp. 376–377). The step bounds are derived on the page.
