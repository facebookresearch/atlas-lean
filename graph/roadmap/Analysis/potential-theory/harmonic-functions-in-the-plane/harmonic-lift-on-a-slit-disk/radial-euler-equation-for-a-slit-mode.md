# Radial Euler equation for a separated slit-disk mode

Let $D$ be the open unit disk with the nonpositive $x$-axis removed. Use the unique polar coordinates $(x,y)=(r\cos\theta,r\sin\theta)$ on $D$ with $0<r<1$ and $-\pi<\theta<\pi$. Fix a real number $k>0$. Let $R:(0,1)\to\mathbb R$ and $\Theta:(-\pi,\pi)\to\mathbb R$ be twice continuously differentiable. Suppose $\Theta$ is not identically zero and satisfies $-\Theta''=k^2\Theta$ on $(-\pi,\pi)$, where primes denote ordinary derivatives. Define $u(r\cos\theta,r\sin\theta)=R(r)\Theta(\theta)$. Then $u_{xx}+u_{yy}=0$ throughout $D$, with derivatives taken in the Cartesian coordinates, if and only if

$$r^2R''(r)+rR'(r)-k^2R(r)=0$$

for every $r\in(0,1)$.

## Depends on

None.

## Proof depends on

- [The planar Laplacian in polar coordinates](../../poisson-integral-formula-on-a-disc/fourier-separation/planar-laplacian-in-polar-coordinates.md)

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346 textbook, 7 June 2021 snapshot (PDF © 2026), https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf, §6.4.1, (6.4.1) and (6.4.3)–(6.4.4), pp. 226–227; §6.5.2, sector reduction to (6.4.3), p. 232.
