# The ordered Markov property is equivalent to factorization, for every finite value type

(Evans, §5.2.1: the factorization property and (5.1)). Let $\alpha$ be a finite type, empty or
not, let $P$ be a law on $\alpha^n$ ($P(x) \ge 0$ for every $x$ and $\sum_x P(x) = 1$), and give
each node $k$ a set `pa k` of parents among $0, \dots, k - 1$. Then $P$ has the ordered Markov
property for these parent sets if and only if there is a Bayesian network on them whose tables
$p_k$ satisfy $P(x) = \prod_{k < n} p_k(x_k \mid x_{\mathrm{pa}(k)})$ for every $x \in \alpha^n$.
This is `orderedMarkov_iff_exists_bayesNet` without the assumption that $\alpha$ is nonempty.
