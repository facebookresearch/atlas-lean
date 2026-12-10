# The total weight splits at every step

For a finite set of states $S$, initial weights
$\mu$, step weights $K_t$, terminal weights $g$ in a commutative semiring and $t \le n$,

$$\sum_{x \in S^{n+1}} \mu(x_0) \prod_{u < n} K_u(x_u, x_{u+1})\, g(x_n)
  = \sum_{s \in S} \alpha_t(s)\, \beta^{(t)}_{n-t}(s).$$

## Sources

- C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the likelihood from the forward and backward values at any step).
