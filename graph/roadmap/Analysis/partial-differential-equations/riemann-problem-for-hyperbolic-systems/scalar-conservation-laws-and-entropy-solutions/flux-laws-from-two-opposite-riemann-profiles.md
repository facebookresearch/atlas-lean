# Flux laws from two opposite Riemann profiles

Consider $u_t+F(u)_x=0$ on the line with a real Lipschitz flux on the state interval $[0,1]$. Perform two experiments with the jump at zero: left and right states $(0,1)$ and $(1,0)$, respectively. Measure the spatial profiles of the canonical $L^1_{\rm loc}$-continuous entropy solutions at one known positive time in each experiment. Use the similarity variable $\xi=x/t$ in each record. The solutions depend only on the restriction of $F$ to $[0,1]$ and are unchanged by an additive flux constant. Normalize $F(0)=0$.

**What the profiles measure.** Require the increasing record $U$ and the decreasing record $V$ to be monotone in their indicated directions, modulo equality almost everywhere, and equal to their specified endstates outside bounded transition regions. For $0<s<1$, define the two inverse speeds by

$$\{\xi:U(\xi)>s\}=(c(s),\infty),\qquad \{\xi:V(\xi)>s\}=(-\infty,d(s)),$$

ignoring ray endpoints. Thus $c$ is nondecreasing, $d$ nonincreasing, both bounded, and only their almost-everywhere values are needed. Form

$$C(s)=\int_0^s c(v)\,dv,\qquad D(s)=\int_0^s d(v)\,dv.$$

For realizable records, $C$ is exactly the greatest convex minorant of $F$, and $D$ the least concave majorant. In particular $C(1)=D(1)=F(1)$. The profiles need not be smooth or strictly monotone; a shock sweeps an interval of state levels at a single speed.

**Simultaneous range and sharp uncertainty.** Require $C(1)=D(1)$ and $C\le D$. For either envelope $G$ define its mandatory contact set $K_G$ as the endpoints together with the interior points at which $G$ is not affine on any open neighborhood. A compatible flux must lie between $C,D$, equal $C$ on $K_C$ and equal $D$ on $K_D$. These conditions, plus Lipschitz continuity, are sufficient. Equivalently put

$$l(s)=\begin{cases}D(s)&s\in K_D,\\ C(s)&\text{otherwise},\end{cases}\qquad h(s)=\begin{cases}C(s)&s\in K_C,\\D(s)&\text{otherwise}.\end{cases}$$

Reject if $l>h$ anywhere. The least required Lipschitz constant is

$$L_* = \sup_{s\ne v}\frac{(l(s)-h(v))_+}{|s-v|}.$$

An infinite value rejects the data even without a prescribed budget. For any finite budget $L\ge0$ the data are feasible exactly when the preceding tests pass and $L\ge L_*$. In that event the pointwise least and greatest compatible fluxes with that budget are

$$F_-(s)=\sup_v\{l(v)-L|s-v|\},\qquad F_+(s)=\inf_v\{h(v)+L|s-v|\},\qquad v\in[0,1].$$

At any one level every value of the closed interval $[F_-(s),F_+(s)]$ is attainable. A simultaneous choice at different levels must still be Lipschitz with constant at most $L$ and meet both obstacles; the pointwise intervals do not assert independent choices. In particular uniqueness at that budget means $F_-=F_+$ everywhere.

## Depends on

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](kruzkov-l1-contraction-and-uniqueness.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)

## Expansion

A good expansion links pages for:

- Identification of the convex and concave flux envelopes from the two entropy profiles.
- Mandatory contacts and the Lipschitz cone bounds for the compatible flux laws.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.5)–(12.1.8), printed pp. 351–352, for the rarefaction in the increasing-characteristic-speed case treated there, conservation form and the shock chord speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the quadratic entropy calculation and admissibility inequality in that setting. The sign of the quadratic entropy production for a straight jump under the book’s increasing-speed hypothesis is posed as an exercise in Exercise 12.1.1, printed p. 353; the admissible-jump sign is the special case used here. The main result is derived here.
