# Alquier-Ridgway concentration of tempered posteriors and their variational approximations

Posteriors with the likelihood raised to a power below one concentrate in Renyi divergence under a prior-mass condition alone, and so do their variational approximations within families containing suitable distributions.

**Theorem (Alquier–Ridgway).** Let $X_1,\dots,X_n$ be i.i.d. from $P_0$, let $\{P_\theta\}$ be dominated with densities $p_\theta$, and for $\alpha\in(0,1)$ let the tempered posterior be

$$
\pi_{n,\alpha}(d\theta\mid X)\propto\prod_{i=1}^np_\theta(X_i)^\alpha\,\pi(d\theta).
$$

Suppose $\varepsilon_n>0$ satisfies $\pi\bigl(\theta:K(P_0,P_\theta)\le\varepsilon_n,\ \int p_0\log^2(p_0/p_\theta)\le\varepsilon_n\bigr)\ge e^{-n\varepsilon_n}$. Then

$$
E\Bigl[\int D_\alpha(P_\theta,P_0)\,\pi_{n,\alpha}(d\theta\mid X)\Bigr]\le\frac{1+\alpha}{1-\alpha}\,\varepsilon_n,
$$

where $D_\alpha$ is the Rényi divergence of order $\alpha$. If $\mathcal{F}$ is a family of probability measures on $\Theta$ containing some $\rho_n$ with $\int K(P_0,P_\theta)\rho_n(d\theta)\le\varepsilon_n$, $\int\int p_0\log^2(p_0/p_\theta)\rho_n(d\theta)\le\varepsilon_n$ and $K(\rho_n,\pi)\le n\varepsilon_n$, then the variational approximation $\tilde\pi_{n,\alpha}=\operatorname{argmin}_{\rho\in\mathcal{F}}K(\rho,\pi_{n,\alpha}(\cdot\mid X))$ satisfies the same bound.

## Expansion

Write the tempered posterior as the minimizer of $\rho\mapsto-\alpha\sum_i\int\log p_\theta(X_i)\rho(d\theta)+K(\rho,\pi)$ via the Donsker–Varadhan formula. Use the identity $E\exp\bigl(-\alpha\sum_i\log(p_0/p_\theta)(X_i)\bigr)=\exp(-n(1-\alpha)D_\alpha(P_\theta,P_0))$ to obtain a PAC-Bayes-type bound for every $\rho$. Evaluate at $\rho$ restricted to the Kullback–Leibler neighbourhood, or at $\rho_n$ in the variational case, and take expectations.

## Depends on

- [Integrals against a power posterior](../../marginal-likelihood-estimation/integral-power-posterior.md)
- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)

## Proof depends on

- [Integrals against a power posterior](../../marginal-likelihood-estimation/integral-power-posterior.md)
- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)
- [Donsker–Varadhan variational formula](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Sources

- P. Alquier and J. Ridgway, *Concentration of tempered posteriors and of their variational approximations*, Annals of Statistics 48(3) (2020), 1475–1497, <https://doi.org/10.1214/19-AOS1855>.
