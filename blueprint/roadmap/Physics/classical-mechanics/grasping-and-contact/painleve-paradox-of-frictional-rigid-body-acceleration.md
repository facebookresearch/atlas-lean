# Painlevé paradox of frictional rigid-body acceleration

For a slender uniform rigid rod sliding on a rough flat plane under Coulomb friction, the acceleration-level normal contact relation $\ddot y_c = A(\theta, \mu)\lambda_n + b$ has strictly negative effective compliance $A(\theta, \mu) < 0$ whenever $\mu > 4/3$ at suitable inclinations, causing non-existence (inconsistency) or non-uniqueness of rigid-body accelerations.

Consider a uniform planar rigid rod of mass $m > 0$, half-length $\ell > 0$, moment of inertia $I_G = \frac{1}{3} m\ell^2$, and angle $\theta \in (0, \pi/2)$ measured counterclockwise from the positive horizontal ground axis, with its lower endpoint $C = (x_G - \ell\cos\theta,\, y_G - \ell\sin\theta)$ sliding leftward ($\dot x_c < 0$) on a rigid flat plane $y = 0$ with Coulomb friction coefficient $\mu > 0$ (so the tangential friction force is $+\mu \lambda_n$ rightward for normal contact force $\lambda_n \ge 0$). Under gravity $g > 0$, the vertical acceleration of $C$ obeys $\ddot y_c = A(\theta, \mu)\lambda_n + b$, where

$$
A(\theta, \mu) = \frac{1}{m}\Big(1 + 3\cos^2\theta - 3\mu\sin\theta\cos\theta\Big), \qquad b = \ell\dot\theta^2\sin\theta - g.
$$

1. **Exact Painlevé threshold $\mu_{\min} = 4/3$.** The coefficient $A(\theta, \mu)$ is strictly negative for some $\theta \in (0, \pi/2)$ if and only if $\mu > 4/3$; the unique minimizer of $\mu_c(\theta) = \frac{1 + 3\cos^2\theta}{3\sin\theta\cos\theta}$ on $(0, \pi/2)$ occurs at $\tan\theta = 2$ ($\cos\theta = 1/\sqrt{5}$, $\sin\theta = 2/\sqrt{5}$), where $\mu_c(\theta) = 4/3$.
2. **Inconsistency and indeterminacy.** Whenever $A(\theta, \mu) < 0$, the unilateral acceleration-level complementarity condition $0 \le \lambda_n \perp A(\theta, \mu)\lambda_n + b \ge 0$ has:

    - **no solution** (inconsistency) whenever $b < 0$ (for example, when $\ell\dot\theta^2\sin\theta < g$);
    - **unique trivial solution** $\lambda_n = 0$ when $b = 0$;
    - **two distinct solutions** (indeterminacy: lift-off $\lambda_n = 0$ and sustained sliding $\lambda_n = -b/A(\theta, \mu) > 0$) whenever $b > 0$.

**Proof.** The planar Newton–Euler equations are $m\ddot y_G = \lambda_n - mg$ and

$$
I_G\ddot\theta = (-\ell\cos\theta)\lambda_n - (-\ell\sin\theta)(\mu\lambda_n) = \ell(\mu\sin\theta - \cos\theta)\lambda_n.
$$

Differentiating $y_c = y_G - \ell\sin\theta$ twice gives

$$
\ddot y_c = \ddot y_G - \ell\cos\theta\,\ddot\theta + \ell\dot\theta^2\sin\theta;
$$

substituting $\ddot y_G$ and $\ddot\theta$ with $I_G = \frac{1}{3} m\ell^2$ yields the exact formulas for $A(\theta, \mu)$ and $b$. On $(0, \pi/2)$, $\sin\theta\cos\theta > 0$, so $A(\theta, \mu) < 0$ iff $\mu > \mu_c(\theta) = \frac{1 + 3\cos^2\theta}{3\sin\theta\cos\theta}$. Setting $t = \tan\theta > 0$ gives $\mu_c(\theta) = \frac{t}{3} + \frac{4}{3t} \ge \frac{4}{3}$ by AM–GM, with equality uniquely at $t = 2$ ($\cos\theta = 1/\sqrt{5}$), proving part 1. For part 2, with $A < 0$: if $b < 0$, then $A\lambda_n + b \le b < 0$ for all $\lambda_n \ge 0$, so no solution exists; if $b = 0$, $A\lambda_n \ge 0$ forces $\lambda_n = 0$; if $b > 0$, both $\lambda_n = 0$ (giving $A\lambda_n + b = b > 0$) and $\lambda_n = -b/A > 0$ (giving $A\lambda_n + b = 0$) satisfy $0 \le \lambda_n \perp A\lambda_n + b \ge 0$.

## Depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](../robot-dynamics-and-control/lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [Unilateral contact complementarity](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/contact-displacement-complementarity.md)

## Proof depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](../robot-dynamics-and-control/lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [Unilateral contact complementarity](../../elasticity-and-structures/contact-and-tribology/contact-and-lubrication/contact-displacement-complementarity.md)

## Background

- [Delassus matrix and frictionless multi-contact LCP](delassus-matrix-and-frictionless-multi-contact-lcp.md): why frictionless contact always has $A \succeq 0$ and never exhibits Painlevé inconsistency.

## Sources

- D. E. Stewart, *Dynamics with Inequalities: Impacts and Hard Constraints*, SIAM, 2011, [doi:10.1137/1.9781611970715](https://doi.org/10.1137/1.9781611970715), Painlevé's problem for the sliding rigid rod.
- B. Brogliato, *Nonsmooth Mechanics: Models, Dynamics and Control*, 3rd ed., Springer, 2016, [doi:10.1007/978-3-319-28664-8](https://doi.org/10.1007/978-3-319-28664-8), the Painlevé paradox in rigid-body frictional contact.
