# Hard-Sphere Contact-Value Equation of State

For a hard-sphere fluid the virial pressure is determined exactly by the contact value of the radial distribution function: $\beta p/\rho=1+\tfrac{2\pi}{3}\rho\sigma^3g(\sigma^+)$.

Let $\sigma>0$, $\beta>0$, $N\ge2$, and let $\mathbb{T}_L=(\mathbb{R}/L\mathbb{Z})^3$ be the periodic cube of side $L>2\sigma$ and volume $V=L^3$, with minimum-image distance $r_{ij}$. The hard-sphere configurational integral is $Q_N(L)=\int_{\mathbb{T}_L^N}\prod_{i<j}\mathbf 1\{r_{ij}\ge\sigma\}\,dX$, assumed positive. Define the pressure by $\beta p=\partial_V\ln Q_N$ under dilation of the cube, the density $\rho=N/V$, and the radial distribution function $g$ on $(0,L/2)$ by

$$
\rho^2 g(r)\,4\pi r^2\,dr\,V=\Bigl\langle\sum_{i\ne j}\mathbf 1\{r_{ij}\in[r,r+dr)\}\Bigr\rangle_N ,
$$

that is, $g$ is the normalized radial density of ordered pairs. Assume $g$ has a right limit $g(\sigma^+)=\lim_{r\downarrow\sigma}g(r)$.

**Theorem.** With these definitions,

$$
\frac{\beta p}{\rho}=1+\frac{2\pi}{3}\rho\sigma^3 g(\sigma^+)=1+4\eta\,g(\sigma^+),\qquad \eta=\frac{\pi\rho\sigma^3}{6}.
$$

More generally, for an even pair potential $\phi\in C^1(0,\infty)$ with range less than $L/2$ and $e^{-\beta\phi}$ absolutely continuous, the same dilation definition gives the virial route

$$
\frac{\beta p}{\rho}=1-\frac{2\pi\beta\rho}{3}\int_0^{\infty}r^3\phi'(r)\,g(r)\,dr ,
$$

and the hard-sphere formula is its contact specialization.

## Context

The contact theorem converts the pressure of hard-core fluids into a single structural number, and it is the standard route by which simulation data and integral-equation solutions are turned into equations of state. It also fixes the contact relation used in scaled particle theory and fundamental measure theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Rescale coordinates $x=Ls$ with $s$ in the unit torus, so that $Q_N(L)=L^{3N}\int\prod_{i<j}\mathbf 1\{L|s_i-s_j|\ge\sigma\}\,ds$. Differentiating in $L$ gives $3N/L$ from the Jacobian plus a boundary term supported on contact configurations, which equals $\tfrac{1}{L}\sigma\cdot\tfrac12\sum_{i\ne j}$ of the pair density at $r=\sigma^+$. Converting $\partial_L$ to $\partial_V$ and expressing the pair density through $g$ yields the formula; the smooth case is the same computation with $\partial_L e^{-\beta\phi(Lr)}$. Prerequisites include differentiation of integrals of indicator functions over moving domains (a coarea or Reynolds transport lemma), the minimum-image convention on the torus, and existence of the one-sided limit of $g$.

## Sources

- [J.-P. Hansen and I. R. McDonald, Theory of Simple Liquids, 4th ed., Academic Press (2013), Sec. 2.5](https://doi.org/10.1016/C2010-0-66723-X)
