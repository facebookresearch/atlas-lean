# Gascheau–Routh stability theorem for the triangular Lagrange points

The equilateral equilibria of the circular restricted three-body problem are linearly stable exactly when the mass parameter satisfies $\mu(1-\mu)<1/27$.

Let primaries of masses $m_1\ge m_2>0$ move on circular orbits about their barycenter. Choose units with $G(m_1+m_2)=1$, unit separation and unit angular velocity, set $\mu=m_2/(m_1+m_2)\in(0,1/2]$, and place the primaries at $(-\mu,0)$ and $(1-\mu,0)$ in the rotating frame. A massless particle at $(x,y)$ obeys

$$
\ddot{x}-2\dot{y}=\frac{\partial\Omega}{\partial x},\qquad \ddot{y}+2\dot{x}=\frac{\partial\Omega}{\partial y},\qquad \Omega(x,y)=\frac{x^2+y^2}{2}+\frac{1-\mu}{r_1}+\frac{\mu}{r_2},
$$

where $r_1$ and $r_2$ are the distances to the two primaries. The triangular points $L_4,L_5=(1/2-\mu,\pm\sqrt{3}/2)$ are equilibria, and the characteristic polynomial of the linearization at either point is

$$
\lambda^4+\lambda^2+\frac{27}{4}\mu(1-\mu)=0.
$$

Consequently:

1. If $27\mu(1-\mu)<1$, equivalently $\mu<\mu_R=(1-\sqrt{23/27})/2\approx0.03852$, all four eigenvalues are distinct and purely imaginary, and $L_4,L_5$ are linearly (spectrally) stable.

2. If $27\mu(1-\mu)=1$, the eigenvalues form a double imaginary pair with a nontrivial Jordan block, and the linearized motion grows linearly in time.

3. If $27\mu(1-\mu)>1$, there is an eigenvalue with positive real part and $L_4,L_5$ are unstable.

For the general three-body problem with masses $m_1,m_2,m_3>0$, the Lagrange equilateral relative equilibrium is linearly stable if and only if

$$
27(m_1m_2+m_2m_3+m_3m_1)<(m_1+m_2+m_3)^2,
$$

which reduces to $27\mu(1-\mu)<1$ in the limit $m_3\to0$.

## Depends on

- [Triangular equilibria of the restricted three-body problem](../../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/triangular-equilibrium.md)
- [Jacobi constant of the rotating equations](../../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/jacobi-constant-eq-of-rotating-equations.md)

## Proof depends on

- [Triangular equilibria of the restricted three-body problem](../../../Physics/classical-mechanics/gravitation-and-orbits/restricted-three-body-problem-and-thrust-only-re/triangular-equilibrium.md)

## Sources

- E. Gascheau, Examen d'une classe d'équations différentielles et application à un cas particulier du problème des trois corps, Comptes Rendus de l'Académie des Sciences (1843).
- E. J. Routh, On Laplace's three particles, with a supplement on the stability of steady motion, Proceedings of the London Mathematical Society (1875), pp. 86-97, [DOI:10.1112/plms/s1-6.1.86](https://doi.org/10.1112/plms/s1-6.1.86).
- C. D. Murray and S. F. Dermott, *Solar System Dynamics*, Cambridge University Press, 1999, [DOI:10.1017/cbo9781139174817](https://doi.org/10.1017/cbo9781139174817).
