# Necessary condition for a tangency in the two-process down map

In the two-process model, the falling sleep pressure can touch the lower threshold without crossing it. Such a tangency is possible only when the circadian amplitude is large enough relative to the mean lower threshold; the source uses tangencies of this kind to locate the gaps of the down map.

**Setting.** Consider the down map $T_d$ of the [two-process model](two-process-circle-map.md), with $\chi_s>0$, $a>0$ (needed to divide by $a$) and $a<H_0^-<H_0^+<1-a$, and let

$$\gamma_s=\sqrt{4\pi^2\chi_s^2+1},\qquad B=2\pi-\arccos\frac{2\pi\chi_s}{\gamma_s}\in\Bigl(\frac{3\pi}2,2\pi\Bigr).$$

**Statement.** If the sleep trajectory $H_s(\cdot,t_0)$ is tangent to the lower threshold $H^-$ at a time $t_{\tan}$, that is $H_s(t_{\tan},t_0)=H^-(t_{\tan})$ and $\partial_tH_s(t_{\tan},t_0)=(H^-)'(t_{\tan})$, then

$$\gamma_s\cos(2\pi t_{\tan}+B)=-\frac{H_0^-}{a},$$

so such a tangency can occur only if

$$a\ge\frac{H_0^-}{\gamma_s}.$$

## Context

In the source, following earlier work, gaps in the map arise when the sleep pressure becomes tangent to the lower threshold or the wake pressure to the upper one, and the source gives the inequality above (printed there as its (4.5), with strict inequality) as its necessary condition for gaps in $T_d$; this page states only the tangency condition. At a gap the map is discontinuous, and its periodic orbits can undergo border collisions, which together with saddle-node tongues organize the bifurcation set. The source treats the upper threshold in the same way, and computes the gap's position and size explicitly.

## Depends on

- [Down and up maps of the two-process model of sleep regulation](two-process-circle-map.md)
- [Sleep Pressure](sleep-pressure.md)
- [Threshold](threshold.md)

## Proof depends on

- [Down and up maps of the two-process model of sleep regulation](two-process-circle-map.md)
- [Sleep Pressure](sleep-pressure.md)
- [Threshold](threshold.md)

## Expansion

Since $\partial_tH_s=-H_s/\chi_s$, the tangency conditions read $H^+(t_0)e^{(t_0-t_{\tan})/\chi_s}=H_0^-+a\sin(2\pi t_{\tan})$ and $-\chi_s^{-1}H^+(t_0)e^{(t_0-t_{\tan})/\chi_s}=2\pi a\cos(2\pi t_{\tan})$. Substituting the first into the second and rearranging gives the displayed equation, the source's (4.3), with $\gamma_s$ and $B$ as in its (4.4). It requires $-1\le-H_0^-/(a\gamma_s)\le1$; the source notes that one of these inequalities always holds and that the other gives the condition on $a$.

## Sources

- M. P. BAILEY, G. DERKS and A. C. SKELDON, "Circle maps with gaps: Understanding the dynamics of the two-process model for sleep–wake regulation", *European Journal of Applied Mathematics* 29(5) (2018) 845–868, <https://doi.org/10.1017/s0956792518000190>; open-access published version: Section 4.1, Eqs. (4.1)–(4.5) and the discussion of which tangency gives a gap.
