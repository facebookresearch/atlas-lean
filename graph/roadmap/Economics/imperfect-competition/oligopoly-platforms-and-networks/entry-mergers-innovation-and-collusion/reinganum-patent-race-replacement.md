# Reinganum uncertain innovation and incumbency

In a stochastic patent race for a drastic innovation, the incumbent keeps earning its current rents until someone innovates, so it invests strictly less than the challenger in equilibrium and is less likely to win; monopoly need not persist.

**Setting.** An incumbent $I$ and a challenger $E$ race with flow R&D spending $x_I,x_E\ge 0$ and hazards $h(x_I),h(x_E)$, where $h$ is twice differentiable, $h(0)=0$, $h'>0$, $h''<0$, $h'(0^+)=\infty$, and $h'(x)\to 0$ as $x\to\infty$. Interest rate $r>0$. Until innovation the incumbent earns flow $\pi_0>0$ and the challenger zero. The innovation is drastic: the winner earns flow $\pi_1>\pi_0$ forever and the loser zero. With $H=h(x_I)+h(x_E)$,

$$
V_I=\frac{\pi_0+h(x_I)\pi_1/r-x_I}{r+H},\qquad V_E=\frac{h(x_E)\pi_1/r-x_E}{r+H}.
$$

**Theorem (Reinganum 1983).** In every Nash equilibrium $(x_I^*,x_E^*)$ with interior investments,

$$
x_I^*<x_E^* ,
$$

so the incumbent wins with probability $h(x_I^*)/H<1/2$.

## Depends on

- [Stochastic patent race](stochastic-patent-race.md)

## Proof depends on

- [Stochastic patent race](stochastic-patent-race.md)

## Expansion

- Each payoff has the form $(A+h(x)\pi_1/r-x)/(r+h(x)+a)$ with $A=\pi_0$ for the incumbent and $A=0$ for the challenger, $a$ the rival hazard.
- The first-order condition is $(h'\pi_1/r-1)(r+h+a)=h'(A+h\pi_1/r-x)$; a larger $A$ strictly lowers marginal returns, so the incumbent's best response lies strictly below the challenger's at every rival hazard.
- Write $V=\pi_1/r$. At an interior equilibrium each first-order condition reads $h'(x_i^*)(V-V_i)=1$. The incumbent can choose zero spending and retain positive value, so $Vh'(x_I^*)>1$. If $x_I^*\ge x_E^*$, then $Vh(x)-x$ is increasing between $x_E^*$ and $x_I^*$ by concavity of $h$. The common denominator $r+H$ and the incumbent's extra flow $\pi_0>0$ imply $V_I>V_E$, while $h'(x_I^*)\le h'(x_E^*)$, contradicting the two first-order conditions.

## Sources

- Jennifer F. Reinganum, Uncertain innovation and the persistence of monopoly, American Economic Review 73(4) (1983), 741-748.
- Race framework: [Loury (1979), Market structure and innovation](https://doi.org/10.2307/1883165); [Lee and Wilde (1980), Market structure and innovation: a reformulation](https://doi.org/10.2307/1884551)
