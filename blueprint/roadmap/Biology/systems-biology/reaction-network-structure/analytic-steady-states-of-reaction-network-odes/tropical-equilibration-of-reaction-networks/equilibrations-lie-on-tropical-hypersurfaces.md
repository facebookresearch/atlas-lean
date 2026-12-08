# Equilibrations lie on tropical hypersurfaces

This page concerns mass-action reaction networks whose rate constants are powers of a small parameter. It asks how the exponent vectors at which species are equilibrated relate to the tropical hypersurfaces of the polynomials on the right-hand sides of the species' equations.

**Setting.** Consider mass-action kinetics with reactions $\sum_i \alpha_{ji} A_i \to \sum_k \beta_{jk} A_k$ and rates $R_j(\mathbf{x}) = k_j \mathbf{x}^{\boldsymbol\alpha_j}$, so that $\dot{\mathbf{x}} = \sum_j k_j (\boldsymbol\beta_j - \boldsymbol\alpha_j)\mathbf{x}^{\boldsymbol\alpha_j}$. Suppose rate constants are powers of a small parameter, $k_j = \bar k_j \epsilon^{\gamma_j}$ with $\bar k_j > 0$ independent of $\epsilon$, and treat $\epsilon$ as a formal parameter. Rescale concentrations $x_i = \epsilon^{a_i}\bar x_i$, with exponent vector $\mathbf a = (a_1, \dots, a_n) \in \mathbb R^n$. Reactions are compared through

$$
\mu_j = \gamma_j + \langle \mathbf{a}, \boldsymbol\alpha_j \rangle .
$$

A reaction $j$ changes species $i$ if $(\boldsymbol\beta_j - \boldsymbol\alpha_j)_i \ne 0$, and the sign of this number is the sign of reaction $j$ on species $i$. For each species $i$, the min-plus polynomial $f_i(\mathbf{a}) = \min_j (\gamma_j + \langle \mathbf{a}, \boldsymbol\alpha_j\rangle)$ takes the minimum over the reactions changing $i$. Its non-linearity locus $\mathcal T_i$ is the set of $\mathbf a$ where this minimum is attained by at least two reactions.

The right-hand side of the equation of species $i$ is the polynomial $P_i(\mathbf{x}) = \sum_j k_j (\beta_{ji} - \alpha_{ji})\mathbf{x}^{\boldsymbol\alpha_j}$. Collect the terms with the same monomial, so that the coefficient $c_{i,\boldsymbol\alpha}$ of $\mathbf x^{\boldsymbol\alpha}$ is the sum of the terms $\bar k_j (\beta_{ji} - \alpha_{ji})\epsilon^{\gamma_j}$ with $\boldsymbol\alpha_j = \boldsymbol\alpha$. Its valuation $v(c_{i,\boldsymbol\alpha})$ is the least exponent of $\epsilon$ that appears in it with a nonzero coefficient, and the sign of the monomial is the sign of that coefficient. The monomials of $P_i$ are those with $c_{i,\boldsymbol\alpha} \ne 0$. The tropical hypersurface of $P_i$ is the set of $\mathbf a \in \mathbb R^n$ at which the minimum of $v(c_{i,\boldsymbol\alpha}) + \langle \mathbf a, \boldsymbol\alpha \rangle$ over the monomials of $P_i$ is attained by at least two monomials.

*Equilibration.* Reactions $j \ne j'$ are *equilibrated on species $i$* at the exponent vector $\mathbf{a}$ if (i) $\mu_j = \mu_{j'}$; (ii) they act on $i$ with opposite signs, $(\boldsymbol\beta_j - \boldsymbol\alpha_j)_i (\boldsymbol\beta_{j'} - \boldsymbol\alpha_{j'})_i < 0$; and (iii) $\mu_k \ge \mu_j$ for every other reaction $k$ that changes species $i$. A *tropical equilibration* is an $\mathbf{a}$ at which every species is equilibrated.

**Proposition.** Assume that, for each species $i$, the reactions changing $i$ have pairwise distinct pairs $(\gamma_j, \boldsymbol\alpha_j)$, and let $f_i(\mathbf{a}) = \min_j (\gamma_j + \langle \mathbf{a}, \boldsymbol\alpha_j\rangle)$ over these reactions. The non-linearity locus of the min-plus polynomial $f_i$ (where the minimum is attained at least twice) is in bijection with the tropical hypersurface of the right-hand side $P_i(\mathbf{x})$: the bijection is the identity of $\mathbb R^n$, so the two sets are equal. Tropical equilibrations are the points of the intersection of these loci over all $i$ at which two minimizing monomials have opposite signs. Without the distinctness assumption this fails: for one species with $A \to 2A$ ($k_1 = 1$) and $A \to 0$ ($k_2 = 2$), $\gamma_1 = \gamma_2 = 0$, the function $f_A(a) = \min(a, a)$ is linear but attains its minimum twice at every $a$, while $P_A = -x$ has an empty tropical hypersurface, yet by the definition of equilibration every $a$ is a tropical equilibration.

## Proof sketch

Take two reactions $j, j'$ that change species $i$ and have $\boldsymbol\alpha_j = \boldsymbol\alpha_{j'}$. By distinctness, $\gamma_j \ne \gamma_{j'}$. So the lowest power of $\epsilon$ in $c_{i,\boldsymbol\alpha_j}$ comes from one reaction only and does not cancel, which gives $v(c_{i,\boldsymbol\alpha}) = \min\{\gamma_j : \boldsymbol\alpha_j = \boldsymbol\alpha\}$. The reaction with the larger $\gamma$ is never minimizing. So the minimum in $f_i$ is attained by two reactions exactly where it is attained by two distinct monomials of $P_i$. The sign of each minimizing monomial is the sign of its minimizing reaction on species $i$. Thus conditions (i)–(iii) at species $i$ say that $\mathbf a \in \mathcal T_i$ and that two minimizing monomials have opposite signs.

## Related topics

- [Chemical reaction network theory](../../../chemical-reaction-network-theory/README.md)

## Sources

- Vincent Noel, Dima Grigoriev, Sergei Vakulenko and Ovidiu Radulescu, "Tropicalization and tropical equilibration of chemical reactions", in *Contemporary Mathematics*, American Mathematical Society, 2014, 261–275, <https://doi.org/10.1090/conm/616/12316>. Preprint version: arXiv:1303.3963 (2013), Section 4, Proposition 4.2, <https://doi.org/10.48550/arXiv.1303.3963>.
