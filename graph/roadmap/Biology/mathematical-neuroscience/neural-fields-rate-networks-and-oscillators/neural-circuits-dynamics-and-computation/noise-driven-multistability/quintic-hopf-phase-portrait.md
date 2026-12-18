# Quintic Hopf normal form and its bistable window

Let $\omega_0 \ne 0$, and for
parameters $\lambda, \beta$ let $g(r) = -r^5 + \lambda r^3 + \beta r$ be the quintic radial field,
$\dot z = ((\beta + \lambda |z|^2 - |z|^4) + i\omega_0) z$ the planar field, and
$a_\pm = \sqrt{(\lambda \pm \sqrt{\lambda^2 + 4\beta})/2}$ the outer ($+$) and inner ($-$)
candidate amplitudes, the square root of a negative number being taken to be $0$. Stability
refers to forward solutions $r(t) \ge 0$ of $\dot r = g(r)$. Then:

* The origin is an equilibrium of both fields. Every $r_0 \ge 0$ has a unique forward solution
  of $\dot r = g(r)$; it stays nonnegative, stays positive if $r_0 > 0$, and is bounded; and
  $r(t) e^{i(\omega_0 t + \varphi_0)}$ solves the planar system.
* A positive $a$ is an equilibrium of $g$ exactly when $a^4 - \lambda a^2 - \beta = 0$, that is,
  when $\lambda^2 + 4\beta \ge 0$ and $a^2$ is one of the two candidate squared amplitudes; when
  $\lambda^2 + 4\beta \ge 0$, a positive candidate squared amplitude gives a positive equilibrium
  $a_\pm$. The derivative of
  $g$ is $-5r^4 + 3\lambda r^2 + \beta$. Positive equilibria are isolated and give circular
  periodic orbits $a e^{i(\omega_0 t + \varphi_0)}$ of period $2\pi / |\omega_0|$, which are not
  constant.
* Supercritical case. If $\lambda < 0$ and $\beta \le 0$, the origin is globally stable. For
  every $\lambda$ and $\beta > 0$, the only positive equilibrium is $a_+$, with $g'(a_+) < 0$; it
  attracts every positive initial amplitude, and the origin is unstable. For $\lambda < 0$,
  $a_+ \to 0$ and $a_+^2 / (\beta / |\lambda|) \to 1$ as $\beta \to 0^+$.
* Subcritical case, $\lambda > 0$. If $\beta < -\lambda^2/4$, the origin is globally stable and
  there is no positive equilibrium. The system is bistable (asymptotically stable origin and an
  asymptotically stable positive equilibrium) exactly when $\lambda > 0$ and
  $-\lambda^2/4 < \beta < 0$. There $0 < a_- < a_+$ are equilibria with $g'(a_-) > 0$ and
  $g'(a_+) < 0$; the origin and $a_+$ are asymptotically stable and $a_-$ is unstable; a
  solution tends to $0$ exactly when $r_0 < a_-$, tends to $a_+$ exactly when $r_0 > a_-$, and
  stays at $a_-$ when $r_0 = a_-$.
* Fold at $\beta = -\lambda^2/4$, $\lambda > 0$: both candidate amplitudes equal
  $a = \sqrt{\lambda/2} > 0$, the only positive equilibrium, with $g'(a) = 0$, nonzero second
  derivative $-4\lambda a$ and $\partial g / \partial \beta = a$ at $a$; both branches tend to
  $a$ as $\beta$ decreases to the fold; the origin is stable; solutions with $r_0 < a$ tend to
  $0$ and those with $r_0 \ge a$ tend to $a$.
* At $\beta = 0$, $\lambda > 0$: $a_- = 0$ and $a_+ = \sqrt{\lambda}$, the limits of the two
  branches as $\beta \to 0^-$; the origin is unstable and $\sqrt{\lambda}$ attracts every
  positive initial amplitude.
* Example $\lambda = 4$: bistability holds exactly for $-4 < \beta < 0$; at $\beta = -2$,
  $a_- = \sqrt{2 - \sqrt 2} \in (0.765, 0.775)$ and $a_+ = \sqrt{2 + \sqrt 2} \in (1.845, 1.855)$.
* For $\beta > 0$, the outer amplitude is continuous in $\lambda$, with value $\beta^{1/4}$ at
  $\lambda = 0$.
* Cubic comparison, $h(r) = \lambda r^3 + \beta r$: for $\lambda > 0$ every positive equilibrium
  $a$ of $h$ has $h'(a) = 2\lambda a^2 > 0$ and is unstable; for $\lambda < 0 < \beta$ the
  equilibrium $\sqrt{-\beta/\lambda}$ attracts every positive initial amplitude, and it tends to
  $\infty$ as $\lambda \to 0^-$.

## Sources

- F. Freyer, J. A. Roberts, P. Ritter and M. Breakspear, "A canonical model of multistability and scale-invariance in biological systems", PLoS Computational Biology 8 (2012), Results, "Bifurcations of a normal form model", Eqs. (1)–(2), Figs. 2–3, https://doi.org/10.1371/journal.pcbi.1002634, for the normal form, its bistable window $-\lambda^2/4 < \beta < 0$ for $\lambda > 0$, and the comparison with the cubic form.
