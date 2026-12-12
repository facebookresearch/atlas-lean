# Quintic normal form of the Hopf bifurcation and its bistable window

Let $\omega_0 \ne 0$. For parameters $\lambda, \beta \in \mathbb{R}$ let $g(r) = -r^5 + \lambda r^3 + \beta r$ be the quintic [radial field](radial-field.md), let $\dot z = \big((\beta + \lambda |z|^2 - |z|^4) + i\omega_0\big) z$ be the [planar field](planar-field.md) on $\mathbb{C}$, and let $a_\pm = \sqrt{(\lambda \pm \sqrt{\lambda^2 + 4\beta})/2}$ be the outer ($+$) and inner ($-$) [candidate amplitudes](amplitude.md). Here the square root of a negative number is taken to be $0$. A [forward solution](is-forward-solution.md) of $\dot r = f(r)$ is a function $r : \mathbb{R} \to \mathbb{R}$ with $r'(t) = f(r(t))$ for every $t \ge 0$, the derivative at $t = 0$ being taken from the right. Stability refers to forward solutions:

- An equilibrium $a$ is [Lyapunov stable](../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-lyapunov-stable.md) for initial values in a set $D$ if for every $\varepsilon > 0$ there is $\delta > 0$ such that every forward solution with $r(0) \in D$ and $\lvert r(0) - a \rvert < \delta$ satisfies $\lvert r(t) - a \rvert < \varepsilon$ for all $t \ge 0$.
- It is [globally stable](../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/is-globally-stable.md) on $D$ if moreover every forward solution with $r(0) \in D$ tends to $a$.
- It is [asymptotically stable](is-asymptotically-stable.md) if $g(a) = 0$, it is Lyapunov stable for initial values in $[0, \infty)$, and for some $\delta > 0$ every forward solution with $r(0) \ge 0$ and $\lvert r(0) - a \rvert < \delta$ tends to $a$.
- The system is [bistable](is-bistable.md) if the origin and some positive equilibrium are both asymptotically stable.

Then:

1. **Solutions.** The origin is an equilibrium of $g$ and of the planar field. For every $r_0 \ge 0$, $\dot r = g(r)$ has a forward solution with $r(0) = r_0$, and any two such solutions agree for $t \ge 0$. Every such solution satisfies $r(t) \ge 0$ for $t \ge 0$, with $r(t) > 0$ if $r_0 > 0$, and is bounded above for $t \ge 0$. For every $\varphi_0$, the function $t \mapsto r(t)\, e^{i(\omega_0 t + \varphi_0)}$ satisfies the planar equation for $t \ge 0$ (from the right at $t = 0$).
2. **Equilibria and cycles.** For $a > 0$: $g(a) = 0$ exactly when $a^4 - \lambda a^2 - \beta = 0$, and exactly when $\lambda^2 + 4\beta \ge 0$ and $a^2$ is one of the candidate squared amplitudes $(\lambda \pm \sqrt{\lambda^2 + 4\beta})/2$. If $\lambda^2 + 4\beta \ge 0$ and a candidate squared amplitude is positive, the corresponding $a_\pm$ is positive, its square is that candidate, and $g(a_\pm) = 0$. The derivative of $g$ is $g'(r) = -5r^4 + 3\lambda r^2 + \beta$. Every positive equilibrium $a$ is isolated among the positive equilibria, and for every $\varphi_0$ the function $t \mapsto a\, e^{i(\omega_0 t + \varphi_0)}$ satisfies the planar equation for all $t$, is periodic with period $2\pi / \lvert \omega_0 \rvert$, and is not constant.
3. **Supercritical case.**
   - If $\lambda < 0$ and $\beta \le 0$, the origin is globally stable on $[0, \infty)$.
   - For every $\lambda$ and every $\beta > 0$, $a_+$ is the only positive equilibrium. It satisfies $a_+ > 0$ and $g'(a_+) < 0$ and is globally stable on $(0, \infty)$, and the origin is not Lyapunov stable for initial values in $[0, \infty)$.
   - For $\lambda < 0$, $a_+ \to 0$ and $a_+^2 / (\beta / \lvert \lambda \rvert) \to 1$ as $\beta \to 0^+$.
4. **Subcritical case.**
   - If $\lambda > 0$ and $\beta < -\lambda^2/4$, the origin is globally stable on $[0, \infty)$ and there is no positive equilibrium.
   - The system is bistable exactly when $\lambda > 0$ and $-\lambda^2/4 < \beta < 0$.
   - In that range, $0 < a_- < a_+$ are equilibria with $g'(a_-) > 0$ and $g'(a_+) < 0$. The origin and $a_+$ are asymptotically stable, and $a_-$ is not Lyapunov stable for initial values in $[0, \infty)$. A forward solution with $r(0) \ge 0$ tends to $0$ exactly when $r(0) < a_-$ and tends to $a_+$ exactly when $r(0) > a_-$, and it stays at $a_-$ when $r(0) = a_-$.
5. **Fold.** Let $\lambda > 0$, $\beta = -\lambda^2/4$ and $a = \sqrt{\lambda/2}$.
   - $a > 0$, $a_- = a_+ = a$, and $a$ is the only positive equilibrium.
   - $g'(a) = 0$, the derivative of $g'$ at $a$ is $-4\lambda a \ne 0$, and the derivative of $g(a)$ with respect to $\beta$ is $a$.
   - Both candidate amplitudes tend to $a$ as the bifurcation parameter decreases to $-\lambda^2/4$.
   - The origin is Lyapunov stable for initial values in $[0, \infty)$. Forward solutions with $0 \le r(0) < a$ tend to $0$, and those with $r(0) \ge a$ tend to $a$.
6. **Subcritical Hopf point.** For $\lambda > 0$ and $\beta = 0$:
   - $a_- = 0$ and $a_+ = \sqrt{\lambda}$, and these are the limits of the two candidate amplitudes as $\beta \to 0^-$.
   - The origin is not Lyapunov stable for initial values in $[0, \infty)$, and $\sqrt{\lambda}$ is globally stable on $(0, \infty)$.
7. **Example.** For $\lambda = 4$ the system is bistable exactly when $-4 < \beta < 0$. At $\beta = -2$, $a_- = \sqrt{2 - \sqrt 2}$ with $0.765 < a_- < 0.775$ and $a_+ = \sqrt{2 + \sqrt 2}$ with $1.845 < a_+ < 1.855$.
8. **Continuity.** For $\beta > 0$ the outer amplitude $a_+$ is continuous in $\lambda$, with value $\beta^{1/4}$ at $\lambda = 0$.
9. **Cubic comparison.** Let $h(r) = \lambda r^3 + \beta r$ be the [cubic field](cubic-field.md).
   - If $\lambda > 0$, every positive equilibrium $a$ of $h$ has $h'(a) = 2\lambda a^2 > 0$ and is not Lyapunov stable for $\dot r = h(r)$ with initial values in $[0, \infty)$.
   - If $\lambda < 0 < \beta$, the equilibrium $\sqrt{-\beta/\lambda}$ of $\dot r = h(r)$ is globally stable on $(0, \infty)$.
   - For $\beta > 0$, $\sqrt{-\beta/\lambda} \to \infty$ as $\lambda \to 0^-$.

## Proof sketch

The amplitude field $g(r) = r(-r^4 + \lambda r^2 + \beta)$ is odd, so it suffices to study $r \ge 0$. Its positive zeros are the real positive roots of the quadratic in $r^2$. For $\lambda > 0$, both $a_\pm^2$ are positive exactly when $\lambda^2 + 4\beta > 0$ and $\beta < 0$. Stability follows from the sign of $g$:
- $g < 0$ for large $r$;
- $g'(0) = \beta$;
- the sign alternates across simple roots.

So the outer root $a_+$ is stable and the inner root $a_-$ is unstable.

## Sources

- Freyer F, Roberts JA, Ritter P, Breakspear M, "A canonical model of multistability and scale-invariance in biological systems" (2012), Results, "Bifurcations of a normal form model" (Equations (1)–(2) and Figures 2–3), <https://doi.org/10.1371/journal.pcbi.1002634>, PMCID PMC3415415.
