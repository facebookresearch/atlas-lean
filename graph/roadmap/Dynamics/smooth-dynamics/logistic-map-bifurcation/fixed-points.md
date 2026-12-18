# Fixed points and multipliers of the logistic map

For $0\le r\le4$, the map $f_r(x)=rx(1-x)$ sends $[0,1]$ into itself. Zero is always fixed and has multiplier $r$. A distinct nonzero fixed point in this interval exists exactly when $r>1$: it is $p_r=1-1/r$, with multiplier $2-r$. Thus $p_r$ is locally asymptotically stable for $1<r<3$ and repelling for $3<r\le4$.

Here local asymptotic stability means that for every $\varepsilon>0$ there is $\delta>0$ such that all $x\in[0,1]$ with $|x-p|<\delta$ satisfy $|f_r^n(x)-p|<\varepsilon$ for all $n\ge0$, and that all starts in some neighborhood converge to $p$. Repelling means that some relative neighborhood of $p$ is eventually left by every other point starting there.

## Expansion

Statement prerequisites:

None. The map, interval and multiplier are specified above.

Proof prerequisites:

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- R. M. May, [“Simple mathematical models with very complicated dynamics”](https://genchanghsu.github.io/2021_Fall_Introduction_to_Theoretical_Ecology/Additional%20readings/May_1976_Nature.pdf#page=2), *Nature* 261 (1976), p. 460, equations (3), (5) and (6): the fixed points, slope and first loss of stability.
- Y. Vorobets, [*Dynamical Systems and Chaos*, Lecture 3](https://people.tamu.edu/~yvorobets/MATH614-2014A/Lect1-03web.pdf), “Classification of fixed points (continued)”: the strict multiplier estimates and their local meaning.
