# Scalar solutions and companion-system solutions

Let $n\ge1$, let $I\subseteq\mathbb R$ be an open interval, possibly empty, and let $q_0,\ldots,q_{n-1}:I\to\mathbb R$ be [continuous](../../../../Topology/topological-spaces/continuous-map.md). Let $\mathcal S$ be the set of real [$C^n$](../continuous-differentiability-on-a-set.md) solutions on $I$ of

$$
u^{(n)}+\sum_{j=0}^{n-1}q_j u^{(j)}=0,
$$

and let $\mathcal V$ be the set of solutions on $I$ of its [companion system](companion-system-of-a-scalar-linear-equation.md). Write the coordinates of $X\in\mathcal V$ as $X=(X_0,\ldots,X_{n-1})^{\mathsf T}$. The map

$$
\mathcal S\longrightarrow\mathcal V,\qquad
u\longmapsto\bigl(u,u',\ldots,u^{(n-1)}\bigr)^{\mathsf T}
$$

is a bijection with inverse $X\mapsto X_0$. This includes $I=\varnothing$.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [The companion system of a scalar linear equation](companion-system-of-a-scalar-linear-equation.md)

## Proof depends on

None.

## Expansion

- Find a source for a proof of the correspondence: that $u\mapsto(u,u',\ldots,u^{(n-1)})^{\mathsf T}$ maps $\mathcal S$ into $\mathcal V$, that $X\mapsto X_0$ maps $\mathcal V$ into $\mathcal S$, and that the two maps are inverse to each other (stated without proof in Teschl, 2012, §1.2, p. 7, (1.16)–(1.18), as the reduction of a higher-order equation to a first-order system by the new dependent variables $(x,x^{(1)},\ldots,x^{(k-1)})$; for this equation that system is (3.104), §3.5, p. 87).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=98), AMS Graduate Studies in Mathematics 140, §1.2, p. 7, (1.16)–(1.18), for the reduction to a first-order system; §3.5, p. 87, (3.102)–(3.104), for the equation and its system; §3.3, pp. 74–75, (3.49)–(3.51) and the proof of Theorem 3.7, for the constant-coefficient case.
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.
