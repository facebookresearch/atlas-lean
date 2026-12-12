
# The optimal recruiting offer splits the surplus

With the [urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md), consider a recruiting firm in the source's deviation problem (Pd) choosing a wage $w$ and a queue length $a > 0$ of applicants currently employed at a lower rung with value $J^-$, who obtain market surplus $E > 0$ elsewhere. With $D = r + \sigma + \lambda_1 q_{i+1}$ and $B = \sigma J_u - \lambda_1 S + \lambda_1 q_{i+1} J_e(w_{i+1})$, the post-hire firm and worker values are

$$J_f(w) = \frac{y - w}{D}, \qquad J_e(w) = \frac{w + B}{D},$$

and the firm solves

$$\max_{w,\, a > 0}\ h(a)\, J_f(w) \quad \text{subject to} \quad q(a)\bigl(J_e(w) - J^-\bigr) = E.$$

At an interior optimum $(w^*, a^*)$, the first-order conditions give

$$J_e(w^*) - J^- = \frac{a^*}{e^{a^*} - 1 - a^*}\, J_f(w^*),$$

and under free entry $h(a^*) J_f(w^*) = C$ (for vacancy cost $C > 0$),

$$J_e(w^*) - J^- = \frac{C}{f(a^*)}, \qquad E = \frac{C\, q(a^*)}{f(a^*)}.$$

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

- [Properties of the urn-ball probabilities](properties-of-the-urn-ball-probabilities.md): $h' = e^{-a}$, $h = a q$, and the definition of $f$.

The two relations follow from eliminating $w$ via the constraint, differentiating the objective in $a$, and substituting the free-entry condition (the source's (17)–(19)).

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4.1, the deviation problem (Pd) with the values (15) and (16), its first-order conditions and the free-entry condition (17), giving (18) and (19). The source applies the problem with $D = r + \sigma + \lambda_1 q_{i+1}$ and $B = \sigma J_u - \lambda_1 S + \lambda_1 q_{i+1} J_e(w_{i+1})$.
