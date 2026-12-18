# Nernst–Einstein Relation and Haven Ratio

The Einstein relation ties the mobility of a Brownian ion to its diffusion coefficient, and the Green–Kubo formula expresses ionic conductivity through a charge diffusion coefficient; the Haven ratio, tracer over charge diffusion coefficient, equals one exactly when distinct-ion velocity cross-correlations integrate to zero.

**Part 1 (Einstein).** Let a particle of charge $q$ in one dimension obey the overdamped Langevin equation $\zeta\,dX_t=qE\,dt+\sqrt{2k_BT\zeta}\,dW_t$ with friction $\zeta>0$, field $E\in\mathbb{R}$, temperature $T>0$ and standard Brownian motion $W$. Then $\mathbb{E}[X_t-X_0]=(qE/\zeta)t$ and, at $E=0$, $\operatorname{Var}(X_t-X_0)=2Dt$ with $D=k_BT/\zeta$. Hence the mobility $u=\lim_{E\to0}\mathbb{E}[\dot X]/E$ satisfies $u=qD/(k_BT)$.

**Part 2 (Green–Kubo and Haven ratio).** Consider $N\ge2$ identical mobile ions of charge $q$ in volume $V$, number density $n=N/V$, in a stationary equilibrium state at temperature $T$ in three dimensions, with velocities $\mathbf v_j(t)$ whose correlations are exchangeable in $j$ and integrable in time. Assume the Green–Kubo formula for the dc conductivity,

$$
\sigma=\frac{1}{3Vk_BT}\int_0^\infty\big\langle\mathbf J(0)\cdot\mathbf J(t)\big\rangle\,dt,\qquad \mathbf J=q\sum_{j=1}^N\mathbf v_j,
$$

and define the tracer and charge diffusion coefficients

$$
D^*=\frac13\int_0^\infty\langle\mathbf v_1(0)\cdot\mathbf v_1(t)\rangle\,dt,\qquad D_\sigma=\frac{1}{3N}\int_0^\infty\Big\langle\sum_{j,k}\mathbf v_j(0)\cdot\mathbf v_k(t)\Big\rangle\,dt,
$$

with $D^*>0$ and $D_\sigma>0$. Then

$$
\sigma=\frac{nq^2D_\sigma}{k_BT},\qquad D_\sigma=D^*+\frac{N-1}{3}\int_0^\infty\langle\mathbf v_1(0)\cdot\mathbf v_2(t)\rangle\,dt,
$$

and the Haven ratio $H_R=D^*/D_\sigma$ satisfies $H_R=1$ if and only if $\int_0^\infty\langle\mathbf v_1(0)\cdot\mathbf v_2(t)\rangle\,dt=0$; in that case $\sigma=nq^2D^*/(k_BT)$ (Nernst–Einstein).

## Context

Comparing tracer diffusion with conductivity through the Haven ratio is the standard probe of correlated ion motion in fast-ion conductors and concentrated electrolytes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 follows by integrating the linear SDE: $X_t-X_0=(qE/\zeta)t+\sqrt{2k_BT/\zeta}\,W_t$, so the mean and variance are as stated and $u=q/\zeta=qD/(k_BT)$. In Part 2, substituting $\mathbf J$ into the Green–Kubo formula gives $\sigma=\frac{q^2}{3Vk_BT}\int_0^\infty\sum_{j,k}\langle\mathbf v_j(0)\cdot\mathbf v_k(t)\rangle dt=\frac{q^2N}{Vk_BT}D_\sigma$. Splitting the double sum into its $N$ diagonal and $N(N-1)$ off-diagonal terms and using exchangeability gives the decomposition of $D_\sigma$, from which the characterization of $H_R=1$ is immediate since $D_\sigma>0$. The foundational prerequisites, taken as hypotheses here, are the derivation of the Green–Kubo formula from linear response theory and the existence of the time integrals; the equivalent Einstein (mean-squared displacement) forms of $D^*$ and $D_\sigma$ need a separate stationarity lemma.

## Sources

- [G. E. Murch, The Haven ratio in fast ionic conductors, Solid State Ionics 7 (1982) 177–198](https://doi.org/10.1016/0167-2738%2882%2990050-9)
- [A. Einstein, Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen, Ann. Phys. 322 (1905) 549–560](https://doi.org/10.1002/andp.19053220806)
