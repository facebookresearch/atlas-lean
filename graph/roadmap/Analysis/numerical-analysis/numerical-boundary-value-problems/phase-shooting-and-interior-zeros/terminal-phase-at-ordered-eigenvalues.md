# Terminal phase at the ordered shooting eigenvalues

Let $u_a(\lambda,\cdot)$ and $\theta_a$ have left angle $\alpha\in[0,\pi)$. Fix the right boundary angle $\beta\in(0,\pi]$. The eigenvalues of the two-point problem are the real $\lambda$ for which the left-normalized solution satisfies

$$
\cos\beta\,u_a(\lambda,b)-\sin\beta\,p(b)u_a'(\lambda,b)=0.
$$

These parameters have a least member and can be listed as $E_0<E_1<\cdots$. At the $n$th one the terminal phase is

$$
\theta_a(E_n,b)=\beta+n\pi\qquad(n=0,1,2,\ldots).
$$

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)

## Proof depends on

- [The left shooting phase increases with the parameter](order-of-the-shooting-phase-in-the-parameter.md)
- [Joint continuity of the solution operator](../../../ordinary-differential-equations/dependence-on-initial-data/continuous-on-linear-solution-operator.md): the linear system (5.44) with fixed left state depends continuously on the parameter over the compact spatial interval.
- [Low-parameter limits of the normalized Prüfer phases](low-parameter-prufer-phase-limits.md)
- [Spectral theorem for regular Sturm–Liouville problems](../../../ordinary-differential-equations/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/eigenfunction-basis.md)

## Expansion

- Prove that, with the fixed left normalization $\theta_a(\lambda,a)=\alpha$, the terminal phase $\lambda\mapsto\theta_a(\lambda,b)$ is continuous on $\mathbb R$ (used without proof in Teschl, 2012, Section 5.5, the crossing argument before Lemma 5.16, p. 169).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=180), AMS Graduate Studies in Mathematics 140, §5.4, p. 156, (5.55), p. 158, (5.62); §5.5, p. 169, matching argument before Lemma 5.16, left equality in (5.92) and Theorem 5.17.
