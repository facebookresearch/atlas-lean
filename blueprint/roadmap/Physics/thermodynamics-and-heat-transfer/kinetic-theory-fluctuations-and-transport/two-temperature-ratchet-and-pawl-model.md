# Balance and stall load of the two-temperature ratchet and pawl

In the two-rate ratchet and pawl model, a vane bath at $T_1$ drives forward steps at rate $\nu e^{-(\varepsilon+L\theta)/k_BT_1}$ and a pawl bath at $T_2$ permits backward steps at rate $\nu e^{-\varepsilon/k_BT_2}$; at equal temperatures the mean rotation is zero without load and backward under any load.

Let $\nu,\varepsilon,\theta,T_1,T_2>0$ and load torque $L\ge0$. The mean net forward stepping rate is $R = \nu\left(e^{-(\varepsilon+L\theta)/k_BT_1}-e^{-\varepsilon/k_BT_2}\right)$. In the model's bookkeeping, a forward step takes heat $\varepsilon+L\theta$ from bath 1, does work $L\theta$ on the load and gives heat $\varepsilon$ to bath 2; a backward step reverses all three.

1. If $T_1 = T_2$ and $L = 0$, then $R = 0$.
2. If $T_1 = T_2$ and $L>0$, then $R<0$.
3. $R>0$ iff $L\theta<\varepsilon(T_1/T_2-1)$; for $T_1>T_2$ the stall load is $L^*\theta = \varepsilon(T_1-T_2)/T_2$.
4. At the stall load the work per heat drawn from bath 1 in this bookkeeping is $L^*\theta/(\varepsilon+L^*\theta) = 1-T_2/T_1$, the [Carnot efficiency](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-efficiency.md).

Item 4 is an identity of the two-rate model, not a claim that a real device attains it: when heat conducted between the baths through the mechanical coupling is included, the engine is irreversible and its efficiency is below the Carnot value.

## Depends on

- [Carnot efficiency of a reversible engine](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-efficiency.md)

## Proof depends on

None.

## Expansion

Items 1 to 3 compare the two exponents, using that $x\mapsto e^{-x}$ is strictly decreasing. Item 4 substitutes $\varepsilon+L^*\theta = \varepsilon T_1/T_2$. The caveat is the analysis of the coupled model in the second source.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 46-1 to 46-4: [Chapter 46](https://www.feynmanlectures.caltech.edu/I_46.html).
- J. M. R. Parrondo and P. Español, Criticism of Feynman's analysis of the ratchet as an engine, *American Journal of Physics* 64 (1996) 1125–1130, [doi:10.1119/1.18393](https://doi.org/10.1119/1.18393).
