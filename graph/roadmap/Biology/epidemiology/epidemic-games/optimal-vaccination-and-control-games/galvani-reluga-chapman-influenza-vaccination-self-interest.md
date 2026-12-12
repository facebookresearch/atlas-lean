# Galvani–Reluga–Chapman influenza vaccination: self-interest versus utilitarian optimum

In an age-structured influenza model with game-theoretic vaccination decisions, the Nash equilibrium has the elderly vaccinating and children not, matching long-standing policy, while the utilitarian optimum vaccinates the children who drive transmission.

Let a population have two age groups, children and adults (elderly), with contact matrix, group sizes and an SIR epidemic with $R_0>1$, and let vaccination of an individual in group $g$ cost $c_g>0$ while infection costs $L_g>0$. Let $\pi_g(p_c,p_a)$ be the infection probability of an unvaccinated member of group $g$ when coverages are $p_c,p_a\in[0,1]$, decreasing in both coverages.

**Theorem (Galvani, Reluga and Chapman, 2007).** Under the hypotheses above, the age-specific Nash equilibrium coverages satisfy $c_g=L_g\pi_g(p_c,p_a)$ for interior groups, and for seasonal and pandemic influenza parameters

$$
\bigl(p_c^{\mathrm{Nash}},p_a^{\mathrm{Nash}}\bigr)\neq\bigl(p_c^{\mathrm{opt}},p_a^{\mathrm{opt}}\bigr),\qquad p_c^{\mathrm{Nash}}<p_c^{\mathrm{opt}},
$$

where the utilitarian optimum minimizes total infections or deaths; the Nash allocation concentrates vaccination in the high-risk elderly while the optimum shifts it to children.

## Depends on

None.

## Proof depends on

- [Payoff in the Bauch–Earn vaccination game](../adaptive-dynamics-of-vaccination-games/payoff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-age-group influenza model and age-specific infection probabilities.
2. Age-specific Nash equilibrium conditions for vaccination.
3. Utilitarian optimization and comparison with the Nash allocation.

## Sources

- [A. P. Galvani, T. C. Reluga and G. B. Chapman, *Long-standing influenza vaccination policy is in accord with individual self-interest but not with the utilitarian optimum*, Proceedings of the National Academy of Sciences USA 104 (2007), 5692-5697](https://doi.org/10.1073/pnas.0606774104)
