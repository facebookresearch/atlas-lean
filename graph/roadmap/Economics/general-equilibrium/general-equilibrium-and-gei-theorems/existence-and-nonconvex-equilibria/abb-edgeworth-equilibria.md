# Aliprantis-Brown-Burkinshaw existence of Edgeworth equilibria

Aliprantis, Brown and Burkinshaw showed that Riesz space economies have Edgeworth equilibria, allocations in the core of every replica, and that under properness each Edgeworth equilibrium is supported by a continuous price as a quasi-equilibrium.

**Setting.** The commodity space $L$ is a Riesz space with a locally convex-solid Hausdorff topology $\tau$ and topological dual $L'$. Consumers $i=1,\dots,m$ have consumption set $L_+$, endowment $\omega_i>0$ with $\omega=\sum_i\omega_i$, and complete, transitive, convex, strictly monotone preferences $\succsim_i$. An allocation $x$ with $\sum_i x_i=\omega$ is an Edgeworth equilibrium if for every $r\ge 1$ the allocation of the $r$-fold replica economy that gives each copy of consumer $i$ the bundle $x_i$ is in the core of that replica.

**Theorem (Aliprantis, Brown and Burkinshaw 1987).**

- If the order interval $[0,\omega]$ is $\tau$-compact and each $\succsim_i$ is $\tau$-continuous on $[0,\omega]$, the set of Edgeworth equilibria is nonempty.
- If in addition each $\succsim_i$ is uniformly $\tau$-proper, every Edgeworth equilibrium $x$ is a quasi-equilibrium for some $p\in L'$ with $p>0$:

$$
p(x_i)=p(\omega_i)\quad\text{and}\quad y\succsim_i x_i\ \Longrightarrow\ p(y)\ge p(\omega_i)\qquad(i=1,\dots,m).
$$

In $\mathbb{R}^{\ell}$ with continuous preferences and interior endowments, Edgeworth equilibria coincide with Walrasian allocations, recovering the Debreu-Scarf theorem.

## Depends on

[Uniformly proper preferences](uniformly-proper-preferences.md)

## Proof depends on

None.

## Expansion

- Show that each $r$-replica has a nonempty equal-treatment core by Scarf's balancedness theorem applied to the finite game.
- Use $\tau$-compactness of $[0,\omega]$ and continuity to get a nested family of nonempty compact sets of core allocations, whose intersection consists of Edgeworth equilibria.
- Show that at an Edgeworth equilibrium $\omega$ is not in the interior of the convex hull of improving net trades; uniform properness supplies the interior point needed to separate by a $\tau$-continuous functional.

## Sources

- [Aliprantis, Brown and Burkinshaw (1987), Edgeworth Equilibria, Econometrica 55, 1109-1137](https://doi.org/10.2307/1911263)
