
# Intergenerational wealth recursion with random returns

Households live for a period of length $T > 0$, each followed by one child who inherits its wealth. Generation $n$ draws a rate of return $r_n$ on wealth and earnings $y_n$, constant over its life. Its momentary utility is $c^{1-\sigma}/(1 - \sigma)$ with $\sigma \ge 1$ (logarithmic when $\sigma = 1$), it discounts at rate $\rho > 0$, and it values after-tax bequests $w$ by $\chi\, w^{1-\sigma}/(1 - \sigma)$ with $\chi > 0$. Bequests are taxed at rate $b \in [0, 1)$, and $r_n \ge \rho$.

Solving the household's problem makes the initial wealth $w_n$ of generation $n$ follow the linear recursion

$$w_{n+1} = \alpha_n w_n + \beta_n, \qquad \alpha_n = \alpha(r_n), \quad \beta_n = \beta(r_n, y_n),$$

with the *effective intergenerational return*

$$\alpha(r) = \frac{e^{rT}}{\chi^{-1/\sigma} (1 - b)^{-1/\sigma} \int_0^T e^{A(r) t}\, dt + (1 - b)^{-1}}, \qquad A(r) = r - \frac{r - \rho}{\sigma},$$

and a positive *effective lifetime earnings* term $\beta(r, y)$. A household of generation $n$ and age $\tau \in [0, T]$ holds wealth

$$w_n(\tau) = \sigma_w(r_n, \tau)\, w_n + \sigma_y(r_n, \tau)\, y_n$$

with $\sigma_w > 0$. The *wealth of the population* is the mixture over ages $\tau$ uniform on $[0, T]$.

With *independent and identically distributed returns and earnings*, the pairs $(\alpha_n, \beta_n)$ are independent and identically distributed, and $w_n$ is independent of $(r_n, y_n)$. The *tail exponent* of the recursion is the positive root $\mu$ of $\mathbb E[\alpha^\mu] = 1$, when it exists and is unique ([the tail exponent equation](the-tail-exponent-equation-has-a-unique-positive-root.md)).

## Depends on

None: the definition is stated directly in terms of random variables and real functions; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy in economies with finitely lived agents", *Econometrica* 79(1):123–157, 2011, <https://doi.org/10.3982/ECTA8416> (version read: the typeset journal article): Section 2 (the household's problem, Assumption 1), Section 3 (the recursion (1)), and Appendix A (the closed forms (4)–(6)). This page writes $\alpha$ in the equivalent form the source uses in its proof of Proposition 3, obtained from (5) by dividing numerator and denominator by $(1 - b) A(r) B(b)$ with $B(b) = \chi^{1/\sigma} (1 - b)^{(1-\sigma)/\sigma}$ and using $(e^{AT} - 1)/A = \int_0^T e^{At}\, dt$, where $A(r) > 0$. The source treats Markov returns and earnings; the i.i.d. case is the one stated on the pages of this card.
