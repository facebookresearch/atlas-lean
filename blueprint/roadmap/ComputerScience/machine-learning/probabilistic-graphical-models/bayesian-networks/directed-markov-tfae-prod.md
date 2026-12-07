# The directed Markov properties are equivalent, for every finite value type

Let
$\alpha$ be a finite type, empty or not, let $P$ be a law on $\alpha^n$ ($P(x) \ge 0$ for every
$x$ and $\sum_x P(x) = 1$), and let $b$ be a Bayesian network on the nodes $0, \dots, n - 1$,
whose tables play no role. The following are equivalent: (F) there is a Bayesian network on the
parent sets of $b$ whose tables $p_k$ satisfy
$P(x) = \prod_{k < n} p_k(x_k \mid x_{\mathrm{pa}(k)})$ for every $x$; (G) $P$ has the global
Markov property for the graph of $b$; (L) $P$ has the local Markov property for it; (O) $P$ has
the ordered Markov property for the parent sets of $b$. This is `directedMarkov_tfae` without
the assumption that $\alpha$ is nonempty, with (F) in product form.
