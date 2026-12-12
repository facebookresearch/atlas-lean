# The ordered Markov property implies the local one, for every finite value type

(Evans, §5.2.1: (5.1) implies (5.2)). Let $\alpha$ be a finite type, empty or not, let $P$ be a
law on $\alpha^n$ ($P(x) \ge 0$ for every $x$ and $\sum_x P(x) = 1$), and let $b$ be a Bayesian
network on the nodes $0, \dots, n - 1$, whose tables play no role. If $P$ has the ordered Markov
property for the parent sets of $b$, in the order $0, \dots, n - 1$, then it has the local Markov
property for the graph of $b$: every node is conditionally independent of its non-descendants
that are not its parents, given its parents. Evans obtains (5.2) from (5.1) by choosing a
topological order for each node; here the single order $0, \dots, n - 1$ suffices.
