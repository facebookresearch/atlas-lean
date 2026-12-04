
# Properties of the urn-ball probabilities

With the [urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md) $h$, $q$ and $f$:

1. $h$ is strictly increasing on $[0, \infty)$ with $h(0) = 0$ and $h(a) \to 1$ as $a \to \infty$, and $h'(a) = e^{-a}$;
2. $h(a) = a\, q(a)$ for every $a \ge 0$;
3. $q$ is continuous and strictly decreasing on $[0, \infty)$, with $0 < q(a) \le 1$ and $q(a) \to 0$ as $a \to \infty$;
4. for $a > 0$, $q(a) = -h(a)/\ln\bigl(1 - h(a)\bigr)$;
5. for $a > 0$, $C\, q(a)/f(a) = C/(e^{a} - 1 - a)$, which is strictly decreasing in $a$;
6. $a \mapsto e^{a} - 1 - a$ is a strictly increasing bijection from $[0, \infty)$ onto $[0, \infty)$; consequently, for $C, S > 0$ and $a > 0$, $C q(a)/f(a) \ge S$ holds exactly when $a \le \bar a$.

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

- Mathlib (pinned), `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` in `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: a function continuous on a convex subset of $\mathbb R$ with positive (negative) derivative at interior points is strictly increasing (decreasing) there.

*Part 1.* $h' = e^{-a} > 0$; the limits are those of $e^{-a}$. *Part 2.* By definition for $a > 0$; both sides are $0$ at $a = 0$. *Part 3.* For $a > 0$ the numerator of

$$q'(a) = \frac{a e^{-a} - (1 - e^{-a})}{a^2} = \frac{(1 + a) - e^{a}}{a^2 e^{a}}$$

is negative, because $e^{a} > 1 + a$. Continuity at $0$ holds because $(1 - e^{-a})/a \to 1$, the derivative of $1 - e^{-a}$ at $0$. So $q$ is strictly decreasing, $q(a) \le q(0) = 1$, and $q > 0$ since $h > 0$ for $a > 0$; $q(a) \le 1/a \to 0$. *Part 4.* $1 - h(a) = e^{-a}$, so $-\ln(1 - h(a)) = a$, and part 2 gives the formula. *Part 5.* Divide the definition of $f$ by $q(a) > 0$. The denominator $e^{a} - 1 - a$ is positive and strictly increasing for $a > 0$, its derivative being $e^{a} - 1 > 0$. *Part 6.* The derivative $e^{a} - 1$ is positive on $(0, \infty)$, the value at $0$ is $0$, and $e^{a} - 1 - a \ge a^2/2 \to \infty$; continuity and the intermediate values make it a bijection onto $[0, \infty)$. Then $C/(e^{a} - 1 - a) \ge S$ means $e^{a} - 1 - a \le C/S = e^{\bar a} - 1 - \bar a$, that is $a \le \bar a$.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 2.2, equation (5) and the remarks after it, and Section 3.3, equation (13) with the statement $h' > 0$, $q' < 0$; Section 4.1, the derivation of (21) from (19). The source states these properties without proof.
