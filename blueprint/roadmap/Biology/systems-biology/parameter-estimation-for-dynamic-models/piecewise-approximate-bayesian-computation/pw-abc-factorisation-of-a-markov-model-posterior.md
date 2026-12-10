# PW-ABC factorisation of a Markov-model posterior

This page is about Bayesian inference for the parameter of a Markov process that is observed at discrete times. It asks how the posterior given all observations relates to the posteriors given single transitions between consecutive observations. This relation is the starting point of piecewise ABC.

**Setting.** Let $\theta \in \mathbb{R}^d$ have prior density $\pi(\theta)$ and let $x = (x_1,\dots,x_n)$, $x_i = x(t_i)$, be observations of a Markov process at times $t_1,\dots,t_n$. Write $\pi(x_i \mid x_{i-1},\theta)$ for the transition density of the process from $x_{i-1}$ to $x_i$. Ignoring the contribution of $x_1$, the likelihood is

$$\pi(x \mid \theta) = \prod_{i=2}^n \pi(x_i \mid x_{i-1}, \theta),$$

and the posterior density is $\pi(\theta \mid x) \propto \pi(x \mid \theta)\,\pi(\theta)$. For $i = 2,\dots,n$ let

$$\varphi_i(\theta) = \frac{\pi(x_i \mid x_{i-1},\theta)\,\pi(\theta)}{\int \pi(x_i \mid x_{i-1},\vartheta)\,\pi(\vartheta)\,d\vartheta},$$

the posterior given one transition started at $x_{i-1}$.

**Theorem.** With $\varphi_i$ as above, one has $\pi(\theta \mid x) \;\propto\; \pi(\theta)^{2-n}\prod_{i=2}^n \varphi_i(\theta)$ as functions of $\theta$.

## Expansion

By Bayes' theorem $\pi(x_i \mid x_{i-1},\theta) = \varphi_i(\theta)\,c_i/\pi(\theta)$ with $c_i$ free of $\theta$. Substituting into the Markov likelihood and multiplying by the prior gives $\pi(\theta)\prod_{i=2}^n \varphi_i(\theta)/\pi(\theta) = \pi(\theta)^{1-(n-1)}\prod_i \varphi_i(\theta)$, which is the stated factorisation.

## Sources

- S. R. White, T. Kypraios, S. P. Preston, "Piecewise Approximate Bayesian Computation: fast inference for discretely observed Markov models using a factorised posterior distribution", Statistics and Computing (2015), Section 2, Eq. (2), <https://doi.org/10.1007/s11222-013-9432-2>, PMCID PMC4470364.
