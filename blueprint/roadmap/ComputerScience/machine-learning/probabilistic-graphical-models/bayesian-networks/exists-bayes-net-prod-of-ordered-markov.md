# Markov laws factorize, for every finite value type

**Markov laws factorize, for every finite value type** ((O) ⇒ (F)). Let $\alpha$ be a finite
type, empty or not, let $P$ be a law on $\alpha^n$, that is $P(x) \ge 0$ for every $x$ and
$\sum_x P(x) = 1$, and give each node $k$ a set `pa k` of parents among $0, \dots, k - 1$. If
$P$ has the ordered Markov property for these parent sets, then there is a Bayesian network $b$
on them whose tables $p_k$ multiply to $P$:
$P(x) = \prod_{k < n} p_k(x_k \mid x_{\mathrm{pa}(k)})$ for every $x \in \alpha^n$. The network
need not be unique: a table row at parent values of probability zero is arbitrary.
