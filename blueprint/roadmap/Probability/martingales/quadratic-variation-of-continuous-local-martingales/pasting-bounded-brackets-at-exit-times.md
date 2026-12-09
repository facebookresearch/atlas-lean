# Pasting bounded brackets at exit times

Let $M$ be a real continuous local martingale with $M_0=0$ for a filtration satisfying the usual conditions. For $n\ge1$ set $\tau_n=\inf\{t\ge0:|M_t|\ge n\}$, with $\inf\varnothing=\infty$, and let $A^n$ be the bracket of the bounded martingale $M^{\tau_n}$. For $m\ge n$ the stopped process $(A^m)^{\tau_n}$ is indistinguishable from $A^n$. Consequently there is a continuous adapted nondecreasing process $A$, starting at zero, such that $A_{t\wedge\tau_n}=A_t^n$ for all $t$ and $n$ almost surely. The same exit times localize $M^2-A$ to true martingales.

## Proof

Stop $(M^{\tau_m})^2-A^m$ at $\tau_n$. Optional stopping on each finite horizon shows that $(M^{\tau_n})^2-(A^m)^{\tau_n}$ is a martingale. Subtract the martingale $(M^{\tau_n})^2-A^n$: the difference of the two bracket candidates is a continuous local martingale of finite variation starting at zero, hence vanishes. This also shows, on taking $m=n$, that $A^n$ is constant after $\tau_n$.

There are countably many pairs of levels, and $\tau_n\uparrow\infty$ almost surely by continuity of the paths. Thus outside a single null set we can set $A_t=A_t^n$ for any $n$ with $t\le\tau_n$. On every compact time interval this agrees with one of the continuous nondecreasing paths. For each fixed $t$ it is the eventual value of the adapted variables $A_t^n$; the usual conditions allow the process to be set to zero on the exceptional null set. Finally, $(M^2-A)^{\tau_n}=(M^{\tau_n})^2-A^n$.

## Depends on

- [Local martingales and localization](local-martingales-and-localization.md)
- [The bracket of a bounded continuous martingale](bracket-of-a-bounded-continuous-martingale.md)

## Proof depends on

- [Optional stopping in continuous time](../optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [A continuous local martingale of finite variation is constant](finite-variation-local-martingale-is-constant.md)

## Sources

- D. Chua, [*Stochastic Calculus and Applications*, §2.4, Quadratic variation](https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), exit-time construction for a continuous local martingale and the stopping identity following the proof.
- M. Cornec and B. Milch, [*Quadratic Variation, Continued*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture24.pdf), Berkeley Stat 205B, Lecture 24 (2003), Theorem 24.2, localization step on p. 24-2.
