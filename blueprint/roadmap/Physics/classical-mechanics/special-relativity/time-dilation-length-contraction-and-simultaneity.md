# Time dilation, length contraction and the relativity of simultaneity

Under a standard Lorentz boost with speed $v$, $|v|<c$, a clock moving with the primed frame runs slow by the factor $\gamma = (1-v^2/c^2)^{-1/2}$, a rod moving along its length is shorter by $1/\gamma$, and, for $v \ne 0$, events simultaneous in one frame but separated along the boost axis are not simultaneous in the other.

Fix $c>0$ and $v$ with $|v|<c$, and put $\gamma = 1/\sqrt{1-v^2/c^2}$. The frame $S'$ moves with velocity $v$ along the $x$-axis of $S$, and coordinates of one event are related by the standard boost

$$x' = \gamma(x - vt),\qquad t' = \gamma\left(t - \frac{vx}{c^2}\right),\qquad y'=y,\qquad z'=z.$$

For two events write $\Delta x = x_2-x_1$ and so on. Then:

1. **Time dilation.** If $\Delta x' = 0$ (the same longitudinal coordinate in $S'$; the transverse coordinates need not agree), then $\Delta t = \gamma\,\Delta t'$; hence $|\Delta t| \ge |\Delta t'|$, with equality iff $v=0$ or $\Delta t'=0$.
2. **Length contraction.** If a rod is at rest in $S'$ with endpoints at $x'_1$ and $x'_2$, rest length $L_0 = |x'_2-x'_1|$, then the distance between the endpoint positions read off at one common time $t$ of $S$ is $L = L_0/\gamma$.
3. **Simultaneity.** If $\Delta t = 0$, then $\Delta t' = -\gamma v\,\Delta x/c^2$, which is nonzero iff $v\ne0$ and $\Delta x\ne0$.
4. **Invariant interval.** $c^2\Delta t'^2 - \Delta x'^2 = c^2\Delta t^2 - \Delta x^2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The inverse boost is $x = \gamma(x'+vt')$, $t = \gamma(t'+vx'/c^2)$, since $\gamma^2(1-v^2/c^2)=1$. Item 1 follows from the inverse formula for $t$ with $\Delta x'=0$; item 2 from $\Delta x' = \gamma(\Delta x - v\,\Delta t)$ with $\Delta t = 0$; item 3 from the formula for $t'$; item 4 by expanding both squares and using $\gamma^2(1-v^2/c^2)=1$. The proper time of a uniformly moving clock and the twin comparison are consequences of item 4.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 15-4 to 15-7: [Chapter 15](https://www.feynmanlectures.caltech.edu/I_15.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 16-2: [Chapter 16](https://www.feynmanlectures.caltech.edu/I_16.html).
- A. Einstein, Zur Elektrodynamik bewegter Körper, *Annalen der Physik* 322 (1905) 891–921, [doi:10.1002/andp.19053221004](https://doi.org/10.1002/andp.19053221004).
