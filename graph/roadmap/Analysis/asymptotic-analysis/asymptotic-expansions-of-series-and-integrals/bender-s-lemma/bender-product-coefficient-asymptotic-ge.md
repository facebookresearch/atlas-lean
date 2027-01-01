# Bender's lemma without a radius condition on the second series

Let $(a_n)$ and $(b_n)$
be real sequences, let $A(z) = \sum_n a_n z^n$ have radius of convergence $\alpha \in [0, \infty]$,
and let $\beta \ge 0$ be a real number with $\beta < \alpha$. Suppose that
$b_{n-1} / b_n \to \beta$ as $n \to \infty$, that $A(\beta) \neq 0$, and, when $\beta = 0$,
that $b_n \neq 0$ for all sufficiently large $n$. Then the coefficients
$c_n = \sum_{k=0}^{n} a_k b_{n-k}$ of the product of the formal power series $\sum_n a_n z^n$ and
$\sum_n b_n z^n$ satisfy $c_n \sim A(\beta) \, b_n$ as $n \to \infty$.

Unlike Bender's original lemma, nothing is assumed about the radius of convergence of
$\sum_n b_n z^n$. Nonvanishing of $b_n$ is assumed only at $\beta = 0$: for $\beta > 0$ the ratio
limit already forces $b_n \neq 0$ for all sufficiently large $n$, since with the convention
$x / 0 = 0$ a zero $b_n$ gives the ratio $0$.
