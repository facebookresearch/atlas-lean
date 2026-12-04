
# The tenure equation has a closed-form solution

Let $s, \delta > 0$, $\Sigma(p) = \tfrac12 s^2 p^2 (1 - p)^2$, $\underline p \in (0, 1)$, and $a = \tfrac12 - \sqrt{1/4 + 2\delta/s^2}$. The boundary value problem

$$\Sigma(p)\, \tau''(p) - \delta\, \tau(p) = -1 \quad (\underline p < p < 1), \qquad \tau(\underline p) = 0, \qquad \tau \text{ bounded near } 1$$

has the unique solution

$$\tau(p) = \frac{1}{\delta} \Bigl[ 1 - \Bigl(\frac{p}{\underline p}\Bigr)^{a} \Bigl(\frac{1 - p}{1 - \underline p}\Bigr)^{1 - a} \Bigr],$$

which is strictly increasing and strictly concave on $[\underline p, 1)$, with $\tau(p) \to 1/\delta$ as $p \to 1$.

## Depends on

None: the statement is about a boundary value problem for real functions; it uses no other page of the graph.

## Proof depends on

- [Power solutions of the learning equation](power-solutions-of-the-learning-equation.md): the solutions of the homogeneous equation for $c = \delta$ and their shape.

The constant $1/\delta$ solves the equation, so every solution is $1/\delta + A g_{a_-} + B g_{a_+}$, with $a_- = a$. Boundedness near $1$ forces $B = 0$, because $g_{a_+} \to \infty$ at $1$, and $\tau(\underline p) = 0$ forces $A = -1/(\delta\, g_{a}(\underline p))$. This is the displayed formula. Since $g_a$ is positive, strictly decreasing and strictly convex with $g_a \to 0$ at $1$, the function $\tau = (1 - g_a/g_a(\underline p))/\delta$ is strictly increasing and strictly concave, and tends to $1/\delta$.

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 4, the equation for expected residual tenure and Lemma 1. The source states that the expected residual duration $\tau(p)$ of a match at belief $p$, until the belief hits $\underline p$ or the match is destroyed, solves this equation; that identification, a Feynman–Kac argument for the stopped and killed belief process, is a planned statement of this card. This page proves the closed form and its shape for the boundary value problem.
