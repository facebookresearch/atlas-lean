# COS method

The COS method prices a European option from the characteristic function $\varphi(\omega; x)$ of the log-price at
maturity: on a truncation interval $[a, b]$ the transition density is replaced by its Fourier-cosine series, whose
coefficients are read off from $\varphi$, so that the price is approximated by the finite sum

$$
e^{-r\Delta t}\sum_{k=0}^{N-1}{}' \operatorname{Re}\{\varphi(\frac{k\pi}{b-a}; x)e^{-ik\pi a/(b-a)}\}V_k,
$$

where $V_k$ are the
cosine coefficients of the payoff and the first term is halved.

## Idea

Risk-neutral pricing needs the transition density, which for many models is known only through its characteristic function. On a
truncation interval the density is replaced by its Fourier-cosine series, whose coefficients are real parts of the characteristic
function at equally spaced frequencies when the density lives on that interval. Substituted into the pricing integral, this turns the
price into an inner product of density coefficients and payoff coefficients; the payoff coefficients of calls and puts are given in
closed form on this card.

## Statements

- [COS pricing formula](cos-pricing-formula.md)
- [Cosine coefficients of vanilla payoffs](cos-coefficients-of-vanilla-payoffs.md)

## Sources

- F. Fang and C. W. Oosterlee, "A novel pricing method for European options based on Fourier-cosine series expansions", *SIAM Journal on Scientific Computing* 31(2):826–848, 2009, <https://doi.org/10.1137/080718061>, Sections 2–3.
