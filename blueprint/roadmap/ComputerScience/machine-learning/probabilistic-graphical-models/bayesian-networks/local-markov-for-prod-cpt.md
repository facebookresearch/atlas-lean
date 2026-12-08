# Factorization implies the local Markov property, for every finite value type

((F) ⇒ (L)). Let $\alpha$ be a finite type, empty or not, and let $b$ and $b'$ be Bayesian
networks with values in $\alpha$ on the nodes $0, \dots, n - 1$ with the same parent sets. Then
the product of the tables $p'_k$ of $b'$,
$P(x) = \prod_{k < n} p'_k(x_k \mid x_{\mathrm{pa}(k)})$, has the local Markov property for the
graph of $b$: under $P$, every node is conditionally independent of its non-descendants that are
not its parents, given its parents (Evans, (5.2)).
