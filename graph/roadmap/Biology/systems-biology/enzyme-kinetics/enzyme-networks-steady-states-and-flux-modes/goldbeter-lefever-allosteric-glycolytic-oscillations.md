# Goldbeter-Lefever theorem: an allosteric enzyme with positive feedback by its product yields sustained glycolytic oscillations

An allosteric enzyme activated by its own product, fed by constant substrate injection, has a unique positive steady state exactly when injection is below the maximal rate, and for suitable parameters it loses stability through Hopf bifurcations, giving glycolytic oscillations.

Let $\alpha,\gamma\ge0$ be dimensionless substrate and product concentrations with $\alpha'=v-\sigma\phi(\alpha,\gamma)$ and $\gamma'=q\sigma\phi(\alpha,\gamma)-k_s\gamma$, injection rate $v>0$, constants $\sigma,q,k_s>0$, and the concerted (Monod-Wyman-Changeux) rate function $\phi=\alpha(1+\alpha)(1+\gamma)^2/\bigl(L+(1+\alpha)^2(1+\gamma)^2\bigr)$ of a dimer with exclusive substrate binding to the active state and product activation, allosteric constant $L>0$.

**Theorem (Goldbeter and Lefever, 1972).** Under the hypotheses above, a positive steady state exists if and only if $0<v<\sigma$, and it is then unique; for suitable parameters $(L,\sigma,q,k_s)$, exhibited in the source, there are critical injection rates $0<v_1<v_2<\sigma$ such that the steady state is unstable for $v_1<v<v_2$ and stable for $v\in(0,v_1)\cup(v_2,\sigma)$, with Hopf bifurcations at $v_1$ and $v_2$ that the source shows give rise to a stable limit cycle:

$$
\operatorname{tr}J(v_i)=0,\ \ \det J(v_i)>0\ \ (i=1,2),\qquad \operatorname{tr}J(v)>0\ \ \text{for}\ v_1<v<v_2 .
$$

Since $\alpha(1+\alpha)<(1+\alpha)^2$, one has $0\le\phi<1$, so $v\ge\sigma$ gives $\alpha'>0$ everywhere and no steady state. For $0<v<\sigma$ the steady state has $\gamma=qv/k_s$ and $\alpha$ the unique solution of $\phi(\alpha,qv/k_s)=v/\sigma$, as $\phi$ increases strictly in $\alpha$ from $0$ towards $1$. Here $J(v)$ is the Jacobian at the steady state.

## Depends on

- [Monod–Wyman–Changeux concerted allosteric model](../../../../Biology/biochemistry/molecular-foundations/cooperativity-and-allostery/mwc-concerted-allosteric-model.md)

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Monod–Wyman–Changeux concerted allosteric model](../../../../Biology/biochemistry/molecular-foundations/cooperativity-and-allostery/mwc-concerted-allosteric-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Concerted allosteric rate law with product activation and the two-variable dimensionless model.
2. Bound phi<1, existence and uniqueness of the positive steady state for 0<v<sigma.
3. Trace and determinant of the Jacobian, Hopf conditions and the critical injection rates.
4. Existence and stability of the limit cycle for the parameters of the source.

## Sources

- [A. Goldbeter and R. Lefever, *Dissipative structures for an allosteric model: application to glycolytic oscillations*, Biophysical Journal 12(10) (1972), 1302-1315.](https://doi.org/10.1016/S0006-3495(72)86164-2)
