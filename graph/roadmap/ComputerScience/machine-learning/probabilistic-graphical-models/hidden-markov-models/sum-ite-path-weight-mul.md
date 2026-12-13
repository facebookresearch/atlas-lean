# Forward–backward decomposition of the paths through a state

For a finite set of states
$S$, initial weights $\mu$, step weights $K_t$, terminal weights $g$ in a commutative semiring,
$t \le n$ and $s \in S$, the paths $x = (x_0, \dots, x_n)$ with $x_t = s$ have total weight

$$\sum_{x_t = s} \mu(x_0) \prod_{u < n} K_u(x_u, x_{u+1})\, g(x_n)
  = \alpha_t(s)\, \beta^{(t)}_{n-t}(s),$$

where $\alpha$ is the forward vector of $\mu$ and $K$ and $\beta$ the backward vector of $K$ and
$g$.

## Sources

- C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the marginal of a latent variable is the product of its forward and backward values); A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (10).
