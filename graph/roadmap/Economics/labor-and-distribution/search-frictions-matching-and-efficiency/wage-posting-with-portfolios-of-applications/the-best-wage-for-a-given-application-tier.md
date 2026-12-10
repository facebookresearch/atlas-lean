
# The best wage for a given application tier

In the [directed search market with several applications per worker](directed-search-market-with-several-applications-per-worker.md), consider a firm whose applicants have fallback utility $u_{i-1} \in [0, 1)$ if its offer fails, and who must give them total utility $u_i \in (u_{i-1}, 1)$, so that its queue length $\lambda$ and wage $w$ satisfy

$$p\, w + (1 - p)\, u_{i-1} = u_i, \qquad p = \frac{1 - e^{-\lambda}}{\lambda}.$$

If the firm keeps a chosen applicant with a probability $r > 0$ that does not depend on $w$, its profit $r\, (1 - e^{-\lambda})(1 - w)$ is strictly concave in $\lambda$ on $[\bar\lambda, \infty)$, where $\bar\lambda = \lambda(\bar w)$ is the queue length at the lower end $\bar w$ of the tier's wage range, with first-order condition

$$u_i - u_{i-1} = e^{-\lambda}(1 - u_{i-1}).$$

## Depends on

- [Directed search market with several applications per worker](directed-search-market-with-several-applications-per-worker.md)

## Proof depends on

The proof is a one-variable optimization; it cites no outside theorem.

The constraint gives $w = u_{i-1} + (u_i - u_{i-1})/p$, so

$$(1 - e^{-\lambda})(1 - w) = (1 - e^{-\lambda})(1 - u_{i-1}) - (u_i - u_{i-1})\, \lambda,$$

using $(1 - e^{-\lambda})/p = \lambda$. This function of $\lambda$ is strictly concave, with derivative $e^{-\lambda} (1 - u_{i-1}) - (u_i - u_{i-1})$. The derivative is positive at $\lambda = 0$ because $u_i < 1$, and it vanishes exactly at $\lambda^*$. Multiplying by $r > 0$ does not move the maximizer.

## Sources
- M. Galenianos and P. Kircher, "Directed search with multiple job applications", *Journal of Economic Theory* 144(2):445–471, 2009, <https://doi.org/10.1016/j.jet.2008.06.007> (version read: the authors' accepted manuscript in LSE Research Online, <https://researchonline.lse.ac.uk/id/eprint/29702/>): Section 3.2, the problems (11)–(14) of high-wage firms and (17)–(19) of low-wage firms, and Section 4.2, (22)–(24), for general tiers.
