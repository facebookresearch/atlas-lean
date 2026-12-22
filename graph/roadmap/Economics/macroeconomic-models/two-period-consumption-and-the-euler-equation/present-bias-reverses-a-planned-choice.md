# Present bias reverses a planned choice

Take [quasi-hyperbolic discounted utility](quasi-hyperbolic-discounted-utility.md) $U_t = U_t^{\beta, \delta}$ with $\beta = 1/2$ and $\delta = 1$ over periods $0, \dots, T$. Eating candy in period $s$ gives an immediate utility benefit $2$ in period $s$ and a delayed health cost $3$ in period $s + 1$ (placing the cost one period later is this page's timing convention: slide 44 says the cost is delayed but does not give the length of the delay); measured against not eating, whose utility stream is identically $0$, it is the utility stream $e^{(s)}$ with $e^{(s)}_s = 2$, $e^{(s)}_{s+1} = -3$ and $e^{(s)}_r = 0$ for every other period $r$. For every period $t$ with $t + 2 \le T$:

1. Eating today is chosen: $U_t(e^{(t)}) = 2 - \tfrac{1}{2} \cdot 3 = \tfrac{1}{2} > 0$.
2. Eating in the next period is rejected when planned today: $U_t(e^{(t+1)}) = \tfrac{1}{2} \cdot (2 - 3) = -\tfrac{1}{2} < 0$.
3. When period $t + 1$ arrives, the computation of item 1 at period $t + 1$ gives $U_{t+1}(e^{(t+1)}) = 2 - \tfrac{1}{2} \cdot 3 = \tfrac{1}{2} > 0$, so the period-$(t+1)$ self eats the candy that the period-$t$ self planned not to eat.

So the period-$t$ ranking of eating in period $t + 1$ against not eating is reversed at period $t + 1$: the decision maker eats more candy than her own earlier plans call for.

## Remarks

The source's claims beyond the statement above. With the same $\beta = 1/2$ and $\delta = 1$, going to the gym has an immediate effort cost $2$ and a delayed health benefit $3$; going today is rejected, since $-2 + \tfrac{1}{2} \cdot 3 < 0$, while going in the next period is chosen when planned today, since $\tfrac{1}{2} \cdot (-2 + 3) > 0$, so the decision maker does less of such investment activities than she plans (slide 45). Under exponential discounting a ranking planned one period ahead carries over to the time of the choice (slides 28 and 29), as [Exponential discounting is dynamically consistent](exponential-discounting-is-dynamically-consistent.md) states.

## Depends on

- [Quasi-hyperbolic discounted utility](quasi-hyperbolic-discounted-utility.md)

## Proof depends on

None.

## Sources

- F. Schilbach, *14.13 Psychology and Economics*, MIT OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12 February 2020): slide 44 (Example 1, eating candy, with $\beta = 1/2$, $\delta = 1$, benefit $2$ and delayed cost $3$: eating today is chosen, eating next week is rejected when planned, and leisure goods are over-consumed relative to long-run plans) and slide 45 (Example 2, going to the gym). <https://ocw.mit.edu/courses/14-13-psychology-and-economics-spring-2020/resources/mit14_13s20_lec3_4/>
