# Environmental transmission as direct transmission in the autonomous model

In the [pulse vaccination model for connected regions](pulse-vaccination-model-for-connected-regions.md) let all coefficients be constant, and let there be no pulses, so that $\overline S$ is constant. Let $W=\bigl(\operatorname{diag}(\mu_i+\gamma_i)-(k_{ij})\bigr)^{-1}$, which exists and has nonnegative entries. Then

$$
R_e=\rho\Bigl(\bigl(\overline S_i\tilde\beta_{ij}\bigr)_{ij}W\Bigr),\qquad\tilde\beta_{ij}=\beta_{ij}+\frac{\xi_j}{\nu_j}\epsilon_{ij} .
$$

So $R_e$ is the reproduction number of the same model without a reservoir and with the direct transmission rates $\tilde\beta_{ij}$. Here $\rho$ is the spectral radius.

## Depends on

- [Pulse vaccination model for connected regions](pulse-vaccination-model-for-connected-regions.md)
- [Next-generation operator and reproduction number in a periodic environment](../../../reproduction-numbers/basic-reproduction-number-in-periodic-environments/next-generation-operator-in-a-periodic-environment.md), for the case of constant $F$ and $V$

## Proof depends on

- [Metzler matrices generate nonnegative semigroups](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-nonneg-of-off-diag-nonne.md)

## Expansion

Compare the statement with Theorem 6 of the cited article.

## Sources

- Cameron Browne, Robert Smith?, Lydia Bourouiba, "From regional pulse vaccination to global disease eradication: insights from a mathematical model of Poliomyelitis", Journal of Mathematical Biology 71(1) (2015), 215–253, <https://doi.org/10.1007/s00285-014-0810-y>; arXiv version (2013), <https://doi.org/10.48550/arXiv.1309.0265>, to which the locators refer: Section 6, Theorem 6.

The proof is derived here.
