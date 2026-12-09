# The backward algorithm

For a finite set of states $S$, initial weights $\mu$, step
weights $K_t$ and terminal weights $g$ in a commutative semiring and $n \in \mathbb{N}$,

$$\sum_{x \in S^{n+1}} \mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})\, g(x_n)
  = \sum_{s \in S} \mu(s)\, \beta^{(0)}_n(s).$$

## Sources

- C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the likelihood from the backward values); A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text, Section 1.3, Eq. (6) (there the forward algorithm, as its steps run forward in time).
