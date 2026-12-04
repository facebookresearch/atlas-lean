
# The optimal recruiting offer splits the surplus

With the [urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md), consider a recruiting firm that chooses a wage $w \in \mathbb R$ and a queue length $a > 0$ of applicants who are currently employed at a lower rung with value $J^- \in \mathbb R$ and who obtain the market surplus $E > 0$ elsewhere. After a hire the firm's value and the worker's value are

$$J_f(w) = \frac{y - w}{D}, \qquad J_e(w) = \frac{w + B}{D},$$

with constants $y, B \in \mathbb R$ and $D > 0$. The firm solves

$$\max_{w,\, a > 0}\ h(a)\, J_f(w) \quad \text{subject to} \quad q(a)\bigl(J_e(w) - J^-\bigr) = E.$$

Write $\Sigma = (y + B)/D - J^-$ for the surplus of a match, $J_f(w) + J_e(w) - J^-$, which does not depend on $w$. Then:

1. if $\Sigma > E$, the problem has exactly one solution $(w^*, a^*)$, with $e^{-a^*} = E/\Sigma$, and at it

    $$J_e(w^*) - J^- = \frac{a^*}{e^{a^*} - 1 - a^*}\, J_f(w^*);$$

2. if moreover $h(a^*) J_f(w^*) = C$ for a vacancy cost $C > 0$ (free entry), then

    $$J_e(w^*) - J^- = \frac{C}{f(a^*)}, \qquad E = \frac{C\, q(a^*)}{f(a^*)};$$

3. if $\Sigma \le E$, the objective is below $0$ for every feasible pair and its supremum $0$ is not attained.

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

- [Properties of the urn-ball probabilities](properties-of-the-urn-ball-probabilities.md): $h = a q$, $h' = e^{-a}$ and $q > 0$.
- Mathlib (pinned), `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` in `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: for the monotonicity of the reduced objective on either side of its critical point.

*Reduction.* For each $a > 0$ the constraint determines the wage: $J_e(w) - J^- = E/q(a)$. Then $J_f(w) = \Sigma - (J_e(w) - J^-) = \Sigma - E/q(a)$, and since $h(a)/q(a) = a$ the objective becomes

$$\varphi(a) = h(a)\, \Sigma - E\, a.$$

*Part 1.* $\varphi'(a) = \Sigma e^{-a} - E$ is strictly decreasing, positive for $a < a^* = \ln(\Sigma/E)$ and negative for $a > a^*$; here $a^* > 0$ because $\Sigma > E$. So $\varphi$ is strictly increasing on $(0, a^*]$ and strictly decreasing on $[a^*, \infty)$, and $a^*$ is its only maximizer on $(0, \infty)$; $w^*$ is the wage the constraint assigns to $a^*$. At $a^*$,

$$J_e(w^*) - J^- = \frac{E}{q(a^*)} = \frac{\Sigma e^{-a^*} a^*}{1 - e^{-a^*}} = \frac{\Sigma a^*}{e^{a^*} - 1},$$

so

$$J_f(w^*) = \Sigma - \frac{\Sigma a^*}{e^{a^*} - 1} = \frac{\Sigma\, (e^{a^*} - 1 - a^*)}{e^{a^*} - 1},$$

and the ratio of the two is $a^*/(e^{a^*} - 1 - a^*)$.

*Part 2.* From part 1 and free entry,

$$J_e(w^*) - J^- = \frac{a^*}{e^{a^*} - 1 - a^*} \cdot \frac{C}{h(a^*)} = \frac{C}{q(a^*)\,(e^{a^*} - 1 - a^*)} = \frac{C}{f(a^*)},$$

using $h = a q$; then $E = q(a^*)(J_e(w^*) - J^-) = C q(a^*)/f(a^*)$.

*Part 3.* Let $\Sigma \le E$ and $a > 0$. If $0 < \Sigma$, then $\Sigma e^{-a} < \Sigma \le E$; if $\Sigma \le 0$, then $\Sigma e^{-a} \le 0 < E$. Either way $\varphi'(a) < 0$, so $\varphi(a) < \varphi(0) = 0$ on $(0, \infty)$, and $\varphi(a) \to 0$ as $a \to 0$.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4.1, the deviation problem (Pd) with the values (15) and (16), its first-order conditions and the free-entry condition (17), giving (18) and (19). The source applies the problem with $D = r + \sigma + \lambda_1 q_{i+1}$ and $B = \sigma J_u - \lambda_1 S + \lambda_1 q_{i+1} J_e(w_{i+1})$. This page lets the wage range over all real numbers and treats the case $\Sigma \le E$, which the source does not discuss.
