
# The tenure equation has a closed-form solution

Let $s, \delta > 0$, $\Sigma(p) = \tfrac12 s^2 p^2 (1 - p)^2$, $\underline p \in (0, 1)$, and $a = \tfrac12 - \sqrt{1/4 + 2\delta/s^2}$. The boundary value problem

$$\Sigma(p)\, \tau''(p) - \delta\, \tau(p) = -1 \quad (\underline p < p < 1), \qquad \tau(\underline p) = 0, \qquad \tau \text{ bounded as } p \to 1 \text{ from below}$$

is solved by

$$\tau(p) = \frac{1}{\delta} \Bigl[ 1 - \Bigl(\frac{p}{\underline p}\Bigr)^{a} \Bigl(\frac{1 - p}{1 - \underline p}\Bigr)^{1 - a} \Bigr],$$

This function is twice continuously differentiable on $(\underline p,1)$ and strictly increasing and strictly concave on $[\underline p,1)$, with $\tau(p)\to 1/\delta$ as $p\to1$ from below.

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 4, the equation for expected residual tenure and Lemma 1. The source states that the expected residual duration $\tau(p)$ of a match at belief $p$, until the belief hits $\underline p$ or the match is destroyed, solves this equation; that identification, a Feynman–Kac argument for the stopped and killed belief process, is a planned statement of this card.
