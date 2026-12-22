# Comparison of zeros for ordered potentials

Let $q_0,q_1$ be continuous real functions on an open interval $J$, with $q_1\le q_0$. For $j=0,1$ let $u_j$ be a nonzero real $C^2$ solution of $-u_j''+q_j u_j=0$ on $J$. Take $c<d$ in $J$ and write $W=u_1u_0'-u_1'u_0$. At each $s\in\{c,d\}$ assume that $u_0(s)=0$ or $W(s)=0$.

Then $u_1$ has a zero in $(c,d)$ unless $u_1$ and $u_0$ are proportional on $(c,d)$. The proportional case requires $q_1=q_0$ throughout $(c,d)$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Wronskian](../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for the ordered pair $(u_1,u_0)$.

## Proof depends on

- [The Prüfer phase crosses half-turns upwards](../../numerical-analysis/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/upward-half-turn-crossings.md)

## Expansion

- Prove that for nonzero real solutions $u_0,u_1$ on $J$ with continuous Prüfer angles $\theta_j$ and radii $\rho_j=\sqrt{u_j^2+(u_j')^2}$, so that $u_j=\rho_j\sin\theta_j$ and $u_j'=\rho_j\cos\theta_j$, the Wronskian satisfies $u_0u_1'-u_0'u_1=\rho_0\rho_1\sin(\theta_0-\theta_1)$ on $J$ (stated without proof in Teschl, 2012, §5.5, (5.97), p. 171).
- Prove that for nonzero real solutions $u_0,u_1$ on $J$ with continuous Prüfer angles $\theta_j$ and radii $\rho_j=\sqrt{u_j^2+(u_j')^2}$, so that $u_j=\rho_j\sin\theta_j$ and $u_j'=\rho_j\cos\theta_j$, if $q_1\le q_0$ on $J$ and $\theta_1(c)\ge\theta_0(c)$, then $\theta_1(x)\ge\theta_0(x)$ for every $x>c$ in $J$ (Teschl, 2012, §5.5, Lemma 5.19, p. 170).
- Prove that for nonzero real solutions $u_0,u_1$ on $J$ with continuous Prüfer angles $\theta_j$ and radii $\rho_j=\sqrt{u_j^2+(u_j')^2}$, so that $u_j=\rho_j\sin\theta_j$ and $u_j'=\rho_j\cos\theta_j$, if $q_1\le q_0$ on $J$ and $\theta_1(x_1)>\theta_0(x_1)$ at some $x_1\in J$, then $\theta_1(x)>\theta_0(x)$ for every $x>x_1$ in $J$ (Teschl, 2012, §5.5, Lemma 5.19, p. 170).
- Prove that for nonzero real solutions $u_0,u_1$ on $J$ with continuous Prüfer angles $\theta_j$ and radii $\rho_j=\sqrt{u_j^2+(u_j')^2}$, so that $u_j=\rho_j\sin\theta_j$ and $u_j'=\rho_j\cos\theta_j$, if $q_1\le q_0$ on $J$, $\theta_1(c)=\theta_0(c)$ and $\theta_1(d)=\theta_0(d)$ for some $c<d$ in $J$, then $q_1=q_0$ on $(c,d)$ (Teschl, 2012, §5.5, Lemma 5.19, p. 170).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=181), AMS Graduate Studies in Mathematics 140, §5.5, pp. 170–171, Theorem 5.20, specialized to unit leading coefficients and zero spectral parameters; see (5.96)–(5.97) on p. 171 for the Wronskian; §5.3, p. 153, (5.43)–(5.45).

## Related topics

- [Sturm separation theorem](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-separation.md)
