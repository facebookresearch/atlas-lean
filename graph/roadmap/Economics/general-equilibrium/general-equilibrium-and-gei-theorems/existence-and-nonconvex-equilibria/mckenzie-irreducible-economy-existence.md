# McKenzie existence theorem for irreducible economies

McKenzie proved that a competitive economy with a convex cone technology has a competitive equilibrium when every consumer can survive and the economy is irreducible, so no group of consumers is cut off from benefiting the rest.

**Setting.** There are $\ell$ commodities and consumers $i=1,\dots,m$. Consumer $i$ has a closed convex consumption set $X_i\subseteq\mathbb{R}^{\ell}$ that is bounded below, a complete, transitive, continuous preference $\succsim_i$ (closed graph) whose strict upper sets $\{x\in X_i:x\succ_i z\}$ are convex, local non-satiation at every point of $X_i$, and endowment $\omega_i\in\mathbb{R}^{\ell}$; let $\omega=\sum_i\omega_i$. Aggregate technology is a closed convex cone $Y\subseteq\mathbb{R}^{\ell}$ with $Y\cap\mathbb{R}^{\ell}_{+}=\{0\}$. An allocation $(x,y)$ is attainable if $x_i\in X_i$, $y\in Y$ and $\sum_i x_i=y+\omega$.

**Survival (classical version).** For each $i$, $(X_i-\omega_i)\cap Y\ne\varnothing$, so the consumer can survive using the production technology without trade. The relative interiors also meet: $\operatorname{ri}\big(\sum_i X_i-\omega\big)\cap\operatorname{ri}Y\neq\varnothing$.

**Irreducibility.** For every partition of the consumers into nonempty sets $I_1,I_2$ and every attainable $(x,y)$ there are $y'\in Y$, $z_i\in X_i$ for $i\in I_2$, and $x_i'\in X_i$ for $i\in I_1$ with $x_i'\succsim_i x_i$ for all $i\in I_1$, $x_i'\succ_i x_i$ for some $i\in I_1$, and

$$
\sum_{i\in I_1}x_i'=y'+\omega-\sum_{i\in I_2}z_i .
$$

**Theorem (McKenzie 1959, 1981).** Under these assumptions there are an attainable $(x^*,y^*)$ and a price vector $p^*\in\mathbb{R}^{\ell}\setminus\{0\}$ such that $p^*\cdot y\le 0=p^*\cdot y^*$ for all $y\in Y$, and for every $i$, $p^*\cdot x_i^*\le p^*\cdot\omega_i$ while $x_i\succ_i x_i^*$ implies $p^*\cdot x_i>p^*\cdot\omega_i$.

Because $Y$ is a cone, equilibrium profits are zero and no ownership shares are needed.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Bound the attainable set using $Y\cap\mathbb{R}^{\ell}_{+}=\{0\}$ and lower-boundedness of the $X_i$, then truncate consumption sets to a large compact cube.
- Obtain a quasi-equilibrium of the truncated economy by a fixed point (Kakutani) argument on prices and demands, and pass to the untruncated economy by convexity and local non-satiation.
- Use survival to give some consumer a strictly cheaper bundle; use irreducibility to propagate positive income to every consumer, turning the quasi-equilibrium into an equilibrium.

## Sources

- [McKenzie (1959), On the Existence of General Equilibrium for a Competitive Market, Econometrica 27, 54-71](https://doi.org/10.2307/1907777)
- [McKenzie (1981), The Classical Theorem on Existence of Competitive Equilibrium, Econometrica 49, 819-841](https://doi.org/10.2307/1912505)
