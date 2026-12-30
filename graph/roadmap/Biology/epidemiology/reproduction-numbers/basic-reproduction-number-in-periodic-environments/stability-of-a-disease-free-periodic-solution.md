# Stability of a disease-free periodic solution of a periodic compartmental model

Let $n, m \ge 1$ and $T > 0$, let $U \subseteq \mathbb R^n \times \mathbb R^m$ be open, and let $f = (f_1, f_2) \colon \mathbb R \times U \to \mathbb R^n \times \mathbb R^m$ be continuous, $T$-periodic in $t$, and continuously differentiable in $(y, z) \in U$ with derivatives continuous in $(t, y, z)$. Consider the equation

$$
\dot y = f_1(t, y, z), \qquad \dot z = f_2(t, y, z),
$$

where $y$ collects the infected and $z$ the uninfected classes. Suppose that:

- $f_1(t, 0, z) = 0$ for all $t$ and all $(0, z) \in U$: without infected individuals there are no infections;
- there is a $T$-periodic solution $(0, z^0(t))$ in $U$, the disease-free periodic solution;
- $\partial_y f_1(t, 0, z^0(t)) = F(t) - V(t)$, where $F$ and $V$ satisfy the assumptions of the [next-generation operator in a periodic environment](next-generation-operator-in-a-periodic-environment.md), with reproduction number $\mathcal R_0$;
- the monodromy matrix of $\dot v = \partial_z f_2(t, 0, z^0(t))\, v$ has spectral radius less than $1$: the solution is stable against disease-free perturbations.

If $\mathcal R_0 < 1$, then the disease-free periodic solution is asymptotically stable. If $\mathcal R_0 > 1$, it is unstable.

## Depends on

- [Next-generation operator and reproduction number in a periodic environment](next-generation-operator-in-a-periodic-environment.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)

## Proof depends on

- [The periodic reproduction number and the Floquet multipliers of the infected subsystem](periodic-reproduction-number-by-floquet-multipliers.md)

## Expansion

A good expansion first finds the locator of the stability theorem in the paper of Wang and Zhao and compares the assumptions on the splitting into new infections and transitions, then gives pages for the block triangular form of the monodromy matrix of the linearization and for the stability of a fixed point of a continuously differentiable map from the spectral radius of its derivative, applied to the map that sends an initial value at time $0$ to the value at time $T$.

## Sources

- W. Wang and X.-Q. Zhao, *Threshold dynamics for compartmental epidemic models in periodic environments*, J. Dynam. Differential Equations 20 (2008), 699–717, <https://doi.org/10.1007/s10884-008-9111-8> (not read; unverified), for the stability theorem.

The statement with the assumptions above is derived here.
