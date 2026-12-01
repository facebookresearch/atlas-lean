# Necessary condition for a gap in the two-process down map

The down map of the two-process model, which sends the start of sleep to the start of the next wake, can jump where the falling sleep pressure only touches the lower threshold. A tangency of this kind is possible only when the circadian amplitude is large enough relative to the mean lower threshold.

**Setting.** Consider the down map $T_d$ of the [circle map of the two-process model](circle-map-of-the-two-process-model.md), with $\chi_s>0$, $a>0$ (needed to divide by $a$) and $a<H_0^-<H_0^+<1-a$, and let

$$\gamma_s=\sqrt{4\pi^2\chi_s^2+1},\qquad B=2\pi-\arccos\frac{2\pi\chi_s}{\gamma_s}\in\Bigl(\frac{3\pi}2,2\pi\Bigr).$$

**Statement.** If the sleep trajectory $H_s(\cdot,t_0)$ is tangent to the lower threshold $H^-$ at a time $t_{\tan}$, that is $H_s(t_{\tan},t_0)=H^-(t_{\tan})$ and $\partial_tH_s(t_{\tan},t_0)=(H^-)'(t_{\tan})$, then

$$\gamma_s\cos(2\pi t_{\tan}+B)=-\frac{H_0^-}{a},$$

so such a tangency can occur only if

$$a\ge\frac{H_0^-}{\gamma_s}.$$

## Context

In the source, gaps in the map arise at tangencies of the sleep pressure with the lower threshold, or of the wake pressure with the upper one, which makes this inequality its necessary condition for a gap in $T_d$. At a gap the map is discontinuous, and its periodic orbits can undergo border collisions, which together with saddle-node tongues organize the bifurcation set. The source treats the upper threshold in the same way, and computes the gap's position and size explicitly.

## Depends on

- [Circle map of the two-process model](circle-map-of-the-two-process-model.md)

## Proof depends on

- [Circle map of the two-process model](circle-map-of-the-two-process-model.md)

## Expansion

Since $\partial_tH_s=-H_s/\chi_s$, the tangency conditions read $H^+(t_0)e^{(t_0-t_{\tan})/\chi_s}=H_0^-+a\sin(2\pi t_{\tan})$ and $-\chi_s^{-1}H^+(t_0)e^{(t_0-t_{\tan})/\chi_s}=2\pi a\cos(2\pi t_{\tan})$. Substituting the first into the second gives $H_0^-+a\sin(2\pi t_{\tan})+2\pi\chi_sa\cos(2\pi t_{\tan})=0$, which is the displayed equation with $\gamma_s$ and $B$ as defined. It is solvable only if $H_0^-/(a\gamma_s)\le1$, because $H_0^->0$ makes the right-hand side $-H_0^-/(a\gamma_s)$ negative, so of the two bounds $-1\le-H_0^-/(a\gamma_s)\le1$ only the lower one can fail. This is the source's condition (4.5).

## Sources

- M. P. BAILEY, G. DERKS and A. C. SKELDON, "Circle maps with gaps: Understanding the dynamics of the two-process model for sleep–wake regulation", *European Journal of Applied Mathematics* 29(5) (2018) 845–868, <https://doi.org/10.1017/s0956792518000190>; published open-access article read in its PDF at <https://doi.org/10.1017/S0956792518000190>: Section 4.1, Eqs. (4.1)–(4.5) and the selection of the tangency from above. The PDF's text layer was checked against the page images for the displays.
