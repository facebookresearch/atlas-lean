# Coherent overlaps at fixed spectral density

Take the simple-spectrum model of a bounded self-adjoint operator: multiplication by the energy coordinate on $L^2(\mu)$, where $\mu$ is a compactly supported Borel probability on the real line. Prescribe a state law $w\,d\mu$ with $w\ge0$ and $\int w\,d\mu=1$. Fix $k\ge1$ probes $g_j\in L^2(\mu)$. The data to be synthesized are the **complex** overlaps $\langle g_j,x\rangle$, with inner products linear in the second argument. The pointwise magnitude $|x|=\sqrt w$ is fixed; only its phase is adjustable. Set

$$v(t)=\sqrt{w(t)}(\overline{g_1(t)},\ldots,\overline{g_k(t)})\in\mathbb C^k,\qquad L(f)=\int v f\,d\mu.$$

Write $R=\{L(f):|f|=1\ \mu\text{-a.e.}\}$ for the overlap range. Write $u_i=\mu(\{t_i\})v(t_i)$ at the distinct atoms $t_i$ of $\mu$, and $\mu_0$ for the nonatomic part of $\mu$. For a vector $u$, let $\mathbb T u=\{\zeta u:|\zeta|=1\}$. Then

$$R=K_0+\sum_i\mathbb T u_i,\qquad K_0=\left\{\int vf\,d\mu_0:|f|\le1\ \mu_0\text{-a.e.}\right\}.$$

The sum here consists of all independent choices of one point per circle, not their convex hull; it converges absolutely, and both $K_0$ and $R$ are compact.

## Depends on

- [Scalar spectral measure of a vector](../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): in the cyclic multiplication model the law of a state $x$ has density $|x|^2$, so the admissible states are the $\sqrt w f$ with $|f|=1$ a.e.

## Proof depends on

- [Krein–Milman theorem](../../duality-and-weak-topologies/krein-milman.md): gives an extreme point of each fiber of the relaxed unit ball over a target.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): identifies the unit ball of $L^\infty(\mu_0)$ with a dual unit ball.
- [Banach–Alaoglu–Bourbaki theorem](../../duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md): weak-star compactness of that ball.
- [Lyapunov convexity theorem](../../../../MeasureTheory/measures/lyapunov-convexity-theorem/lyapunov-convexity.md): the nonatomic part of the statement is a statement of the same type, proved by the same extreme-point route.

## Expansion

- Extreme points of the relaxed unit ball cut out by finitely many complex linear constraints: off the atoms they have unit modulus $\mu_0$-a.e.
- Continuity of the vector sum $(\zeta_i)\mapsto\sum_i\zeta_iu_i$ on the product of unit circles when $\sum_i\|u_i\|<\infty$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, and (3.37)–(3.38), printed p. 106, for the spectral law and cyclic multiplication model.

The main result is derived here.
