# Factorization implies the ordered Markov property, for every finite value type

((F) ⇒ (O)). Let $\alpha$ be a finite type, empty or not, and let $b$ be a Bayesian network with
values in $\alpha$ on the nodes $0, \dots, n - 1$, with table $p_k(\cdot \mid x_{\mathrm{pa}(k)})$
at node $k$. Then the product of the tables,
$P(x) = \prod_{k < n} p_k(x_k \mid x_{\mathrm{pa}(k)})$, has the ordered Markov property for the
parent sets of $b$: under $P$, every node is conditionally independent of the earlier nodes that
are not its parents, given its parents (Evans, (5.1), for the order $0, \dots, n - 1$).
