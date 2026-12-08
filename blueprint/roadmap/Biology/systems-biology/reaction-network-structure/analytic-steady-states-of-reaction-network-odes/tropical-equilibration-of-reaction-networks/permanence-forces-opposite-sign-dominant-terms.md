# Permanence forces opposite-sign dominant terms

This page concerns mass-action systems whose rate constants are powers of a small parameter, truncated to their dominant monomials in each equation. It asks what terms each equation of such a truncated system must contain when the truncated system is permanent.

**Setting.** Consider mass-action kinetics with reactions $\sum_i \alpha_{ji} A_i \to \sum_k \beta_{jk} A_k$ and rates $R_j(\mathbf{x}) = k_j \mathbf{x}^{\boldsymbol\alpha_j}$, so that $\dot{\mathbf{x}} = \sum_j k_j (\boldsymbol\beta_j - \boldsymbol\alpha_j)\mathbf{x}^{\boldsymbol\alpha_j}$. Suppose rate constants are powers of a small parameter, $k_j = \bar k_j \epsilon^{\gamma_j}$ with $\bar k_j$ independent of $\epsilon$, and rescale concentrations $x_i = \epsilon^{a_i}\bar x_i$. In the equation for $\bar x_i$ the reaction $j$ then has order $\epsilon^{\mu_j - a_i}$, where

$$
\mu_j = \gamma_j + \langle \mathbf{a}, \boldsymbol\alpha_j \rangle .
$$

A term of the equation for species $i$ is a *production* term if its coefficient $(\boldsymbol\beta_j - \boldsymbol\alpha_j)_i$ is positive and a *degradation* term if it is negative. The *tropically truncated system* keeps, in each equation, only the dominant monomials, that is the terms of lowest order in $\epsilon$, and removes all others.

*Permanence.* A system is *permanent* if there are constants $C_- > 0$ and $C_+ > 0$, renormalization exponents $\mathbf a$ and a time $T_0(\mathbf x(0))$, all independent of $\epsilon$ as $\epsilon \to 0$, such that the renormalized concentrations satisfy $C_- < \bar x_i(t) < C_+$ for all $t > T_0(\mathbf x(0))$ and every $i$.

**Lemma.** If a tropically truncated system (keeping only dominant monomials in each equation) is permanent, then each of its equations has at least two terms, one production and one degradation term.

## Proof sketch

A slow, quasi-steady regime for species $i$ needs a dominant production term balanced by a dominant degradation term of the same order; otherwise the species would grow or decay at the leading-order rate, and its renormalized concentration could not stay between $C_-$ and $C_+$.

## Related topics

- [Chemical reaction network theory](../../../chemical-reaction-network-theory/README.md)

## Sources

- Vincent Noel, Dima Grigoriev, Sergei Vakulenko and Ovidiu Radulescu, "Tropicalization and tropical equilibration of chemical reactions", in *Contemporary Mathematics*, American Mathematical Society, 2014, 261–275, <https://doi.org/10.1090/conm/616/12316>. Preprint version: arXiv:1303.3963 (2013), Section 3, Lemma 3.3, <https://doi.org/10.48550/arXiv.1303.3963>.
