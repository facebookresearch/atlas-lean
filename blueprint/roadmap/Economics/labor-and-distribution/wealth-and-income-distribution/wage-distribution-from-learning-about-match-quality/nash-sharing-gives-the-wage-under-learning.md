
# Nash sharing gives the wage under learning

In the [job-matching economy with learning](job-matching-economy-with-learning.md), suppose that on an interval of beliefs the three value equations hold, that $W$ and $J$ are twice differentiable there, and that Nash sharing $\beta J = (1 - \beta)(W - U)$ holds on the interval and at $p_0$. Then on the interval

$$w(p) = (1 - \beta)\, b + \beta\, \bigl[\bar\mu(p) + \lambda J(p_0)\bigr].$$

## Depends on

- [Job-matching economy with learning about match quality](job-matching-economy-with-learning.md)

## Proof depends on

The proof is algebra on the three value equations; it cites no outside theorem.

Write $D = W - U$, so $W'' = D''$ and the worker's equation reads $w = (r + \delta) D - \Sigma D'' + rU$. The firm's equation reads $\bar\mu - w = (r + \delta) J - \Sigma J''$. Sharing gives $\beta J = (1 - \beta) D$ and, differentiating twice, $\beta J'' = (1 - \beta) D''$. Multiplying the worker's equation by $1 - \beta$ and the firm's by $\beta$, the right-hand sides other than $rU$ agree, so

$$(1 - \beta)\, w - \beta\, (\bar\mu - w) = (1 - \beta)\, rU, \qquad w = \beta \bar\mu + (1 - \beta)\, rU.$$

Finally, by the unemployment equation and sharing at $p_0$,

$$(1 - \beta)\, rU = (1 - \beta)\, b + (1 - \beta)\lambda D(p_0) = (1 - \beta)\, b + \beta \lambda J(p_0).$$

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 3.2, Proposition 1 with the wage (3.6), and its proof in the Appendix. The source also states that the Nash maximization (3.4) is equivalent to the sharing rule (3.5); this page takes the sharing rule as its hypothesis.
