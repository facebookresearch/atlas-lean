# Fixed points and multipliers of the logistic map

For $0\le r\le4$, the map $f_r(x)=rx(1-x)$ sends $[0,1]$ into itself. Zero is always fixed and has multiplier $r$. A distinct nonzero fixed point in this interval exists exactly when $r>1$: it is $p_r=1-1/r$, with multiplier $2-r$. Thus $p_r$ is locally asymptotically stable for $1<r<3$ and repelling for $3<r\le4$.

Here local asymptotic stability means that for every $\varepsilon>0$ there is $\delta>0$ such that all $x\in[0,1]$ with $|x-p|<\delta$ satisfy $|f_r^n(x)-p|<\varepsilon$ for all $n\ge0$, and that all starts in some neighborhood converge to $p$. Repelling means that some relative neighborhood of $p$ is eventually left by every other point starting there.

## Where the branches come from

On the interval, $0\le x(1-x)=1/4-(x-1/2)^2\le1/4$. The parameter bound therefore matters: the critical value $f_r(1/2)=r/4$ cannot escape the interval. The fixed-point equation factors as $x(r-1-rx)=0$. Keep the root zero before dividing. At $r=0$ the whole interval maps to zero; for $0<r<1$ the algebraic second root is negative; at $r=1$ it coincides with zero.

## What a multiplier tests

The multiplier at a fixed point $p$ is $f_r'(p)=r(1-2p)$. If its absolute value is less than one, continuity of the derivative and the mean value theorem give $|f_r(x)-p|\le q|x-p|$ near $p$ for some $q<1$. A sufficiently small interval about $p$ is trapped and its iterates converge to $p$. If the absolute value is greater than one, the reverse estimate with a factor greater than one forces each sufficiently near, distinct orbit to leave that neighborhood. At an endpoint use the relative neighborhood in $[0,1]$.

Substituting $p_r$ gives $2-r$. The negative sign for $2<r<3$ reverses the side of sufficiently small perturbations; it does not make their sizes grow. At $r=3$ the multiplier is $-1$, so this *strict* test decides neither attraction nor repulsion. It does not prove that a new cycle exists.

## Depends on

None. The map, interval and multiplier are specified above.

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- R. M. May, [“Simple mathematical models with very complicated dynamics”](https://genchanghsu.github.io/2021_Fall_Introduction_to_Theoretical_Ecology/Additional%20readings/May_1976_Nature.pdf#page=2), *Nature* 261 (1976), p. 460, equations (3), (5) and (6): the fixed points, slope and first loss of stability.
- Y. Vorobets, [*Dynamical Systems and Chaos*, Lecture 3](https://people.tamu.edu/~yvorobets/MATH614-2014A/Lect1-03web.pdf), “Classification of fixed points (continued)”: the strict multiplier estimates and their local meaning.
