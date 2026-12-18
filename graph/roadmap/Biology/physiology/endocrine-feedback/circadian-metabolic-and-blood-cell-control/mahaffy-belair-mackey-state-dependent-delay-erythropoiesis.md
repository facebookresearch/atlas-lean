# Mahaffy-Belair-Mackey state-dependent-delay erythropoiesis theorem

In the Mahaffy-Belair-Mackey erythropoiesis model the state-dependent quantity is a moving boundary for the age of mature-cell death; it does not affect stability, which is governed by $(\lambda+\gamma)(\lambda+k)+Ae^{-\lambda T}$, with $T$ the fixed precursor delay.

Let mature erythrocytes $M$ and erythropoietin $E$ obey the source's model, in which precursors mature after a fixed delay $T>0$, $E$ is regulated by a smooth decreasing feedback of $M$, and mature cells die at an age given by a moving boundary that depends on the state but does not feed back on $(M,E)$. At the homeostatic equilibrium let $\gamma>0$ be the linearized mature-cell loss rate, $k>0$ the hormone clearance rate and $A>0$ the linearized loop gain.

**Theorem (Mahaffy, Belair and Mackey, 1998).** Under the hypotheses above the characteristic function of the linearization factors as

$$
\Delta(\lambda)=(\lambda+\gamma)\bigl[(\lambda+\gamma)(\lambda+k)+Ae^{-\lambda T}\bigr].
$$

If $A\le\gamma k$ the equilibrium is locally asymptotically stable for every $T\ge0$. If $A>\gamma k$, let $\omega_0>0$ solve $(\omega_0^2+\gamma^2)(\omega_0^2+k^2)=A^2$; then there is $T_0>0$ such that the equilibrium is asymptotically stable for $T<T_0$ and unstable for $T>T_0$, a pair $\pm i\omega_0$ crossing into the right half-plane at $T=T_0$.

## Depends on

None.

## Proof depends on

- [Delay-independent stability of the two-delay glucose–insulin model](../mathematical-homeostasis/glucose-insulin-delay-models/delay-independent-stability-of-the-two-delay-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Erythropoiesis model with a fixed precursor delay and a moving boundary for the age of mature-cell death, which is state dependent
2. Linearization at the homeostatic equilibrium and the factorization of the characteristic function, the boundary factor contributing only a negative root
3. Stability analysis of the delay factor: delay-independent stability for small loop gain and a Hopf crossing at a critical delay otherwise

## Sources

- [J. M. Mahaffy, J. Belair and M. C. Mackey, *Hematopoietic model with moving boundary condition and state dependent delay: applications in erythropoiesis*, J. Theor. Biol. 190 (1998), 135-146](https://doi.org/10.1006/jtbi.1997.0537)
