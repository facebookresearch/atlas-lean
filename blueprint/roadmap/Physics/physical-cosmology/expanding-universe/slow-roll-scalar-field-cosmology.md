# Slow-roll scalar field cosmology

A homogeneous scalar field $\varphi(t)$ with potential $V$ in a spatially flat expanding universe obeys a damped oscillator equation with friction $3H$. The universe accelerates exactly when $\dot\varphi^2 < V$, that is, when the kinetic energy is below half the potential energy, and the slow-roll parameters of $V$ measure how long this can last.

Let $G > 0$ and $V \colon \mathbb{R} \to \mathbb{R}$ of class $C^2$. A *flat scalar-field cosmology* is a pair of functions $a \colon I \to (0, \infty)$ of class $C^2$ and $\varphi \colon I \to \mathbb{R}$ of class $C^2$ on an open interval $I$ such that, with $H = \dot a / a > 0$,

$$
\ddot\varphi + 3H\dot\varphi + V'(\varphi) = 0, \qquad H^2 = \frac{8\pi G}{3}\Big(\tfrac12 \dot\varphi^2 + V(\varphi)\Big) .
$$

Its energy density and pressure are $\rho = \tfrac12\dot\varphi^2 + V(\varphi)$ and $p = \tfrac12\dot\varphi^2 - V(\varphi)$. Where $V > 0$, the *potential slow-roll parameters* are

$$
\epsilon_V = \frac{1}{16\pi G}\Big(\frac{V'}{V}\Big)^2, \qquad \eta_V = \frac{1}{8\pi G}\,\frac{V''}{V} ,
$$

and the *Hubble slow-roll parameter* is $\epsilon_H = -\dot H / H^2$.

1. $\dot\rho = -3H(\rho + p) = -3H\dot\varphi^2$ and $\dot H = -4\pi G\, \dot\varphi^2 \le 0$.
2. $\epsilon_H = \dfrac{3}{2}\, \dfrac{\dot\varphi^2}{\tfrac12\dot\varphi^2 + V(\varphi)}$, where the denominator is $\rho = 3H^2/(8\pi G) > 0$. Hence $\epsilon_H \ge 0$, and $\epsilon_H < 3$ exactly where $V(\varphi) > 0$. Moreover $\ddot a / a = H^2 (1 - \epsilon_H)$, so $\ddot a > 0$ if and only if $\epsilon_H < 1$, if and only if $\dot\varphi^2 < V(\varphi)$, equivalently $p < -\rho/3$.
3. The *slow-roll system* replaces the two equations by $H^2 = \tfrac{8\pi G}{3} V(\varphi)$ and $3H\dot\varphi = -V'(\varphi)$. Along any solution of it with $V > 0$, $\epsilon_H = \epsilon_V(\varphi)$, and on an interval of times where $\varphi$ is strictly monotone and $V' \neq 0$, the number of e-folds from $t_1$ to $t_2 > t_1$, with $\varphi_1 = \varphi(t_1)$ and $\varphi_2 = \varphi(t_2)$, is

    $$
    N = \int H\, dt = 8\pi G \int_{\varphi_2}^{\varphi_1} \frac{V(\varphi)}{V'(\varphi)}\, d\varphi .
    $$

The slow-roll system is an approximation to the full system, accurate when $\epsilon_V$ and $|\eta_V|$ are small and the solution has approached the slow-roll attractor $\dot\varphi \simeq -V'/(3H)$; small potential parameters are necessary, not sufficient. For constant $V > 0$, for example, $\epsilon_V = \eta_V = 0$, yet initial data dominated by kinetic energy give $\epsilon_H$ close to $3$ at first (part 2). This page states the slow-roll system as a definition; how well its solutions track solutions of the full system is a separate question that a refining page would state with explicit error bounds.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: differentiate $\rho$ and use the field equation, then differentiate $H^2 = \tfrac{8\pi G}{3}\rho$. Part 2: $\epsilon_H = 4\pi G\dot\varphi^2 / H^2$ and $\ddot a / a = \dot H + H^2$. Part 3: in the slow-roll system $\dot H = -4\pi G\dot\varphi^2$ still holds exactly, since differentiating $H^2 = \tfrac{8\pi G}{3} V$ and substituting $V' = -3H\dot\varphi$ gives it; to get $\epsilon_V$, compute $\epsilon_H$ directly from $H^2 = \tfrac{8\pi G}{3} V$, which gives $\dot H/H = \dot\varphi V'/(2V)$ and with $\dot\varphi = -V'/(3H)$ yields $\epsilon_V$; the e-fold integral changes variables from $t$ to $\varphi$ using $dt = d\varphi / \dot\varphi$. [Quadratic inflation](e-folds-of-quadratic-slow-roll-inflation.md) evaluates these formulas for $V = \tfrac12 m^2\varphi^2$.

## Sources

- A. H. Guth, "Inflationary universe: A possible solution to the horizon and flatness problems", *Physical Review D* 23 (1981), 347–356. [doi:10.1103/PhysRevD.23.347](https://doi.org/10.1103/PhysRevD.23.347)
- A. D. Linde, "Chaotic inflation", *Physics Letters B* 129 (1983), 177–181. [doi:10.1016/0370-2693(83)90837-7](https://doi.org/10.1016/0370-2693%2883%2990837-7)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 9, "Inflation". [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-9)
- A. R. Liddle, P. Parsons and J. D. Barrow, "Formalizing the slow-roll approximation in inflation", *Physical Review D* 50 (1994), 7222–7232, [arXiv:astro-ph/9408015v1](https://arxiv.org/abs/astro-ph/9408015v1), §2.1, Eqs. (2.6)–(2.8): the potential slow-roll parameters, their smallness as a necessary but not sufficient condition, and the attractor assumption.
