# Bender's lemma on coefficients of a product of power series

Let $(a_n)$ and $(b_n)$ be
real sequences such that $A(z) = \sum_n a_n z^n$ has radius of convergence $\alpha \in [0, \infty]$,
and let $\beta \ge 0$ be a real number with $\beta < \alpha$. Suppose that $b_n \neq 0$ for all
sufficiently large $n$, that $b_{n-1} / b_n \to \beta$ as $n \to \infty$, and that
$A(\beta) \neq 0$. Then the coefficients $c_n = \sum_{k=0}^{n} a_k b_{n-k}$ of the product of the
formal power series $\sum_n a_n z^n$ and $\sum_n b_n z^n$ satisfy $c_n \sim A(\beta) \, b_n$ as
$n \to \infty$.

Bender's lemma as stated in the source also assumes that $\sum_n b_n z^n$ has radius of
convergence $\beta$. That statement is the special case of this one in which that radius condition
holds; the condition is not needed.

The hypothesis that $b_n$ is eventually nonzero makes the ratios $b_{n-1} / b_n$ meaningful; with
the convention $x / 0 = 0$ the statement fails at $\beta = 0$ without it: for $A(z) = 1 + z$ and
$b$ vanishing at every even index and growing fast at odd indices, every ratio is $0$ while the
even product coefficients stay nonzero.

## Sources

- Dennis E. Davenport, Louis W. Shapiro, Lara K. Pudwell, and Leon C. Woodson, "The Boundary of Ordered Trees," Journal of Integer Sequences 18 (2015). Source file: <https://cs.uwaterloo.ca/journals/JIS/VOL18/Davenport/dav3.tex> (Bender's lemma, lines 521-523).
