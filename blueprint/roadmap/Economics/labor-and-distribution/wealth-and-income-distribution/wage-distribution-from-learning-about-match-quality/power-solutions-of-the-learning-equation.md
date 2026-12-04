
# Power solutions of the learning equation

Let $s > 0$, $\Sigma(p) = \tfrac12 s^2 p^2 (1 - p)^2$ on $(0, 1)$, and for a real $a$ let $g_a(p) = p^a (1 - p)^{1 - a}$. Then:

1. $\Sigma(p)\, g_a''(p) = \tfrac12 s^2 a (a - 1)\, g_a(p)$ for $p \in (0, 1)$;
2. for $c > 0$, the equation $\tfrac12 s^2 a(a - 1) = c$ has the two roots $a_\pm = \tfrac12 \pm \sqrt{1/4 + 2c/s^2}$, with $a_- < 0$ and $a_+ > 1$;
3. $g_{a_-}$ is positive, strictly decreasing and strictly convex on $(0, 1)$, with $g_{a_-}(p) \to 0$ as $p \to 1$; and $g_{a_+}(p) \to \infty$ as $p \to 1$;
4. every solution of $\Sigma(p)\, g''(p) = c\, g(p)$ on a subinterval of $(0, 1)$ is $A\, g_{a_-} + B\, g_{a_+}$ for constants $A$ and $B$.

## Depends on

None: the statement is about real functions; it uses no other page of the graph.

## Proof depends on

- Mathlib (pinned), `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` in `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: monotonicity from the sign of the derivative.

*Part 1.* $g_a'/g_a = a/p - (1 - a)/(1 - p) = (a - p)/(p(1 - p))$, and

$$\frac{g_a''}{g_a} = \Bigl(\frac{g_a'}{g_a}\Bigr)^2 + \Bigl(\frac{g_a'}{g_a}\Bigr)' = \frac{(a - p)^2 - p(1 - p) - (a - p)(1 - 2p)}{p^2 (1 - p)^2} = \frac{a(a - 1)}{p^2 (1 - p)^2}.$$

*Part 2.* The quadratic $a^2 - a - 2c/s^2$ has discriminant $1 + 8c/s^2 > 1$.

*Part 3.* For $a = a_- < 0$, $g_a'/g_a = (a - p)/(p(1 - p)) < 0$, and $g_a''/g_a = a(a - 1)/(p^2(1 - p)^2) > 0$. The exponent $1 - a_-$ of $1 - p$ is positive, so $g_{a_-} \to 0$ at $1$. For $a_+ > 1$ that exponent is negative, so $g_{a_+} \to \infty$.

*Part 4.* The equation is a second-order linear equation with continuous coefficients ($\Sigma > 0$ on $(0, 1)$), so its solutions form a two-dimensional space. $g_{a_-}$ and $g_{a_+}$ solve it by part 1 and are linearly independent, because their ratio $(p/(1 - p))^{a_+ - a_-}$ is not constant.

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): the homogeneous parts of the closed forms (3.8) for the rents, of Lemma 1 for expected tenure and of (5.5) for the ergodic density, all of which are combinations of these power functions. The source uses them without stating this lemma.
