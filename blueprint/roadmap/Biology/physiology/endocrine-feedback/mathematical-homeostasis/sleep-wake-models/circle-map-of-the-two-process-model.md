# Circle map of the two-process model

The two-process model of sleep regulation reduces to a one-dimensional map of time, the sleep map, which sends the time at which sleep starts to the time at which the next sleep starts. Read modulo one day, the sleep map gives the circle map of the two-process model.

**Definition.** In the two-process model of sleep regulation, a homeostatic sleep pressure rises during wake and falls during sleep, and switches between the two states occur at an upper and a lower threshold modulated by a circadian process. As the source defines it, time is scaled so that the circadian period is $1$ and the pressure so that its asymptotes in sleep and wake are $0$ and $1$. The thresholds are $H^\pm(t)=H_0^\pm+a\sin(2\pi t)$, and the parameters satisfy

$$\chi_s>0,\qquad\chi_w>0,\qquad a\ge0,\qquad a<H_0^-<H_0^+<1-a .$$

The pressure during a sleep starting at $t_0$ on the upper threshold and during a wake starting at $t_0$ on the lower threshold is

$$H_s(t,t_0)=H^+(t_0)\,e^{(t_0-t)/\chi_s},\qquad H_w(t,t_0)=1-\bigl(1-H^-(t_0)\bigr)e^{(t_0-t)/\chi_w}.$$

The *down map* $T_d$ and the *up map* $T_u$, both $\mathbb R\to\mathbb R$, send $t_0$ to the first times after $t_0$ at which $H_s(T_d(t_0),t_0)=H^-(T_d(t_0))$ and $H_w(T_u(t_0),t_0)=H^+(T_u(t_0))$, respectively. The *sleep map* is $T_s=T_u\circ T_d$. The *circle map of the two-process model* is the map

$$t_0\mapsto T_s(t_0)\bmod 1,\qquad t_0\in[0,1),$$

of $[0,1)$, identified with the circle $\mathbb R/\mathbb Z$, into itself.

A time $t_0$ *generates a $(p,q)$ periodic orbit* ($p$ sleeps in $q$ days) if

$$T_s^{\,p}(t_0)=t_0+q\qquad\text{and}\qquad T_s^{\,j}(t_0)-t_0\notin\mathbb N\ \ \text{for }j=1,\dots,p-1 .$$

## Context

The parameter constraints are the source's conditions for the pressure to decrease during sleep, increase during wake, and start and stay in $(0,1)$ from any start on a threshold. The source states that the periodicity of the thresholds implies $T_i(t_0+1)=T_i(t_0)+1$ for $i=d,u,s$, its (2.6); this is background from the source, not part of the definition. Where $T_s$ is monotonic, the source uses (2.6) to view $T_s$ as the degree-one lift of the circle map above, and states that its rotation number $\lim_{n\to\infty}(T_s^n(t_0)-t_0)/n$ exists and is independent of $t_0$. A $(p,q)$ orbit then has $\gcd(p,q)=1$ and rotation number $q/p$, by the theory of monotone circle maps the source cites. For $a=0$ every start repeats with the natural period

$$T_{\mathrm{nat}}=\chi_s\log\frac{H_0^+}{H_0^-}+\chi_w\log\frac{1-H_0^-}{1-H_0^+},$$

the sum of the sleep and wake durations. The map can be discontinuous; the source locates its gaps through [tangencies of the sleep pressure with the lower threshold](necessary-condition-for-a-tangency-in-the-two-process-down-map.md) and of the wake pressure with the upper one. The source computes the saddle-node tongues and border-collision curves of the bifurcation set numerically, with a small-amplitude approximation.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The source introduces the circle map as the map of which $T_s$ is a degree-one lift, and plots it as $T_s \bmod 1$ on $[0,1]$; the definition above uses that representation, which needs no property of $T_s$ beyond its definition. The translation property (2.6), which the source derives from the periodicity of the thresholds, is recorded in the Context.

## Sources

- M. P. BAILEY, G. DERKS and A. C. SKELDON, "Circle maps with gaps: Understanding the dynamics of the two-process model for sleep–wake regulation", *European Journal of Applied Mathematics* 29(5) (2018) 845–868, <https://doi.org/10.1017/s0956792518000190>; open-access published version: Section 2.1, Eqs. (2.1)–(2.6), the parameter constraints (2.3), the degree-one lift of a circle map and the rotation number; Figure 2 (the maps $T_i \bmod 1$); Section 2.2, the definition of a $(p,q)$ periodic orbit; Section 3, Eq. (3.1).
