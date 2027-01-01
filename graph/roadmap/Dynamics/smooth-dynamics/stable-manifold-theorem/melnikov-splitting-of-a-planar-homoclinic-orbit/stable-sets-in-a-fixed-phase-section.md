# Fixed-phase slices give the stable and unstable sets of the return map

Let $U\subseteq\mathbb R^2$ be open and let $X:\mathbb R\times U\to\mathbb R^2$ be smooth and $2\pi$-periodic in its first variable. Let $p:\mathbb R\to U$ be $2\pi$-periodic and satisfy $p'(\tau)=X(\tau,p(\tau))$ for every $\tau\in\mathbb R$. Fix $\theta\in\mathbb R$. For $a\in U$, let $x(t;\theta,a)$ be the maximal solution of $\dot x(t)=X(\theta+t,x(t))$ with $x(0)=a$. The return map is $P_\theta(a)=x(2\pi;\theta,a)$ where defined, with inverse $P_\theta^{-1}(a)=x(-2\pi;\theta,a)$ where defined. The point $p(\theta)$ is fixed by $P_\theta$. Suppose the derivative of $P_\theta$ there has one eigenvalue of modulus less than one and one of modulus greater than one. For either sign $\sigma\in\{1,-1\}$, the points $a\in U$ for which $P_\theta^{\sigma n}(a)$ exists for every integer $n\ge0$ and tends to $p(\theta)$ as $n\to\infty$ are exactly those for which $x(\sigma t;\theta,a)$ exists for every $t\ge0$ and $\|x(\sigma t;\theta,a)-p(\theta+\sigma t)\|\to0$ as $t\to\infty$. The sign $1$ gives the stable set and the sign $-1$ the unstable set.

## Depends on

- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, AMS Graduate Studies in Mathematics 140 (2012), author-hosted April 2012 preliminary version, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf, §13.3, p. 335, discussion following (13.12).
