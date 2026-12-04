# Stopping time for hitting an open set

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0})$ be a filtered measurable space and let $X$ be an adapted, right-continuous process in a metric space $E$ with its Borel sigma-algebra. For an open set $O\subseteq E$ put $\tau_O=\inf\{s\ge0:X_s\in O\}$, where $\inf\varnothing=+\infty$. Then $\tau_O$ is an optional time in the strict-event sense: $\{\tau_O<t\}\in\mathcal F_t$ for every finite $t\ge0$. If the filtration is right-continuous, then $\tau_O$ is a [stopping time](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md), that is, $\{\tau_O\le t\}\in\mathcal F_t$ for every finite $t\ge0$.

The [rational-time test](rational-time-test-for-open-set-hits.md) proves the strict-event claim. For a finite $t\ge0$, the events $\{\tau_O<t+1/n\}$ decrease to $\{\tau_O\le t\}$. For each $u>t$ we can start the intersection at an $N$ with $t+1/N<u$. Every event in that tail is in $\mathcal F_u$, so the intersection is in $\bigcap_{u>t}\mathcal F_u=\mathcal F_t$. The same argument works at $t=0$ and does not require $\tau_O$ to be finite. In particular it applies to continuous paths and to filtrations satisfying the usual conditions; completeness is not needed.

Without right-continuity of the filtration, even a continuous adapted process may have an [open-set hitting time that is not a stopping time](an-open-set-hitting-time-need-not-stop.md). By contrast, a continuous adapted process hits [closed sets at stopping times](hitting-times-of-closed-sets-by-continuous-adapt.md) without this condition on the filtration. In particular the first time such a $[0,1]$-valued process reaches $\{0,1\}$ is a stopping time for any filtration to which it is adapted.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Rational-time test for open-set hits](rational-time-test-for-open-set-hits.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](hitting-times-of-closed-sets-by-continuous-adapt.md)

## Sources

- Klaus Ritter, [*Stochastic Differential Equations*](https://math.rptu.de/fileadmin/AG_Computational_Stochastics/Files_of_Lectures/sde_2019.pdf), Kaiserslautern, winter semester 2018/19, §II.1, pp. 22–23, Theorems 5 and 9 (strict and non-strict events, and hitting times).
- I. Karatzas and S. E. Shreve, [*Brownian Motion and Stochastic Calculus*](https://link.springer.com/book/10.1007/978-1-4612-0949-2), 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, §1.2 (stopping times and optional times).
