# A variational test for decay between rigid plates

Fix a Rayleigh number $R>0$ and a Prandtl number $P>0$. Use thermal diffusion time and unit depth for a Boussinesq layer without bulk heating. Fix a horizontal period $a>0$ in each direction and put $D=(0,a)^2\times(0,1)$. The lower and upper plates are rigid and held at temperatures $1$ and $0$, respectively. The conductive temperature is $1-z$ at height $z$.

Take real trial fields $(u,\theta)\ne(0,0)$, a velocity and a temperature disturbance, in $H^1(D)^3\times H^1(D)$. Thus the fields and their first weak derivatives are square integrable. Require weak divergence $\nabla\cdot u=0$, matching traces across opposite vertical faces and zero traces of both fields at $z=0,1$. Write $w$ for the vertical component of $u$ and $\|\cdot\|_2$ for the volume $L^2(D)$ norm, summing squares over all components for vectors and matrices. Set

$$
\begin{aligned}
N_R(u,\theta)&=\|\theta\|_2^2+\frac{\|u\|_2^2}{PR},\\
Q_R(u,\theta)&=\|\nabla\theta\|_2^2+\frac{\|\nabla u\|_2^2}{R}-2\int_D w\theta\,dV.
\end{aligned}
$$

Here $dV$ denotes volume measure. The infimum

$$
\lambda_a(R)=\inf_{(u,\theta)}\frac{Q_R(u,\theta)}{N_R(u,\theta)}
$$

over these fields is attained. Equivalently, one may minimize $Q_R$ subject to $N_R=1$. For this fixed period, $\lambda_a(R)=0$ if and only if $Q_R$ is nonnegative on every admissible pair and vanishes on at least one nonzero admissible pair.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../boussinesq-nondimensionalization-and-the-rayleigh-number.md)
- [Sobolev class](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Weak divergence](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)
- [Sobolev traces on bounded Lipschitz domains](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Weak subsequences of bounded Sobolev sequences](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Sobolev extension for Lipschitz domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/stein-universal-sobolev-extension.md)
- [Rellich compactness on bounded extension domains](../../../../Analysis/function-spaces/rellich-kondrachov-theorem/sobolev-embeddings-on-extension-domains/rellich-compactness-on-bounded-extension-domains.md)
- [Weak lower semicontinuity of convex functions](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/weak-lower-semicontinuity-of-convex-functions.md)

## Sources

- J. Földes, N. E. Glatt-Holtz, G. Richards and J. P. Whitehead, [*Hydrodynamic stability in the presence of a stochastic forcing: A case study in convection*](https://par.nsf.gov/servlets/purl/10618377), *Physica D* 465 (2024), 134196, §§2.1–2.2, p. 3, (4)–(9); §§3.1–3.2, pp. 4–5, (13)–(14), (20)–(25), Theorem 1, part 1, and discussion after Theorem 2; Appendix A.1, p. 11, Lemma 7. Here the forcing amplitude is zero and the prescribed profile is $\tau(z)=1-z$; the horizontal period is written $a$ rather than $L$.
