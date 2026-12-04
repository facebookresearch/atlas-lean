# Uniqueness in the three-equation New Keynesian model

Let $0 < \beta < 1$, $\kappa > 0$, $\sigma > 0$ and $\phi_\pi, \phi_y \ge 0$. Inflation $\pi_t$, the output gap $y_t$ and the nominal rate $i_t$ satisfy the source's
equation (5),

$$\pi_t = \kappa y_t + \beta\pi_{t+1},\qquad y_t = y_{t+1} - \sigma^{-1}\bigl(i_t - \pi_{t+1} + \log\beta\bigr),$$

$$i_t = \max\bigl\{0,\ -\log\beta + \phi_\pi\pi_t + \phi_yy_t + \nu_t\bigr\},$$

with a monetary policy shock $\nu_t$, and assume

$$\kappa(\phi_\pi - 1) + (1 - \beta)\phi_y > 0 .$$

Suppose this model, with $i_t$ as the bounded variable and $\nu_t$ as its shock, satisfies Assumptions 1–3 of the
[otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md). Then:

1. The model is purely forward-looking, and

    $$M_{1,1} = \frac{\sigma}{\sigma + \kappa\phi_\pi + \phi_y} \in (0, 1) .$$

2. If $\nu_t = 0$ for all $t > S$, for some $S$, then for any initial state the model with the bound has exactly one solution, and it eventually escapes the bound.
3. For every $T \ge 1$, $M$ is a P-matrix with

    $$\det M = \Bigl(\frac{\sigma}{\sigma + \kappa\phi_\pi + \phi_y}\Bigr)^T,$$

    which tends to $0$ as $T \to \infty$.

*Proof.* The equations contain no lagged endogenous terms, so the model is purely forward-looking. Its steady state has $\pi = y = 0$ and
$i = -\log\beta > 0$.

- *Part 1.* By step (a) of [uniqueness in purely forward-looking models](uniqueness-in-purely-forward-looking-models.md), a unit forcing term in
    period $1$ leaves the economy at its steady state from period $2$ on. In period $1$, with hats for deviations from the steady state,

    $$\hat\pi_1 = \kappa\hat y_1,\qquad \hat y_1 = -\sigma^{-1}\hat\imath_1,\qquad \hat\imath_1 = \phi_\pi\hat\pi_1 + \phi_y\hat y_1 + 1 .$$

    Substituting, $\hat\imath_1(1 + (\kappa\phi_\pi + \phi_y)/\sigma) = 1$, which gives $M_{1,1}$. The assumed inequality gives $\kappa\phi_\pi + \phi_y > \kappa > 0$, so $M_{1,1} \in (0, 1)$.

- *Part 2.* This is part 1 of the linked page, since $M_{1,1} > 0$.
- *Part 3.* By step (a) there, $M$ is upper triangular with every diagonal entry equal to $M_{1,1}$, so its determinant is $M_{1,1}^T$, and by step (b) it is a
    P-matrix. Since $0 < M_{1,1} < 1$, $M_{1,1}^T \to 0$. $\square$

The source assumes the inequality "to ensure determinacy without the ZLB", citing Bullard and Mitra; Assumptions 1–3 are taken here as
hypotheses. It states parts 1–3, with the value of $M_{1,1}$ from "standard calculations", in its Section 4.3, applying Corollary 2. Part 2 is stated here
for shocks that vanish after finitely many periods. The source's further claim that, for any $\varepsilon > 0$ and large enough $T$, changing one entry of $M$
by $\varepsilon$ makes its determinant negative, and its discussion of a response to the price level, are not stated here. The proof is this page's own.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [Uniqueness in purely forward-looking models](uniqueness-in-purely-forward-looking-models.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 4.3, equation (5) and the computation of $M_{1,1}$ and $\det M$ after it (manuscript pp.21–22).
