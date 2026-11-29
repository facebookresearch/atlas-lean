# Normal modes of a string with fixed ends

On $[0,L]$ with fixed ends, the separated solutions of $u_{tt} = c^2u_{xx}$ are the standing waves $\sin(n\pi x/L)\cos(\omega_nt+\varphi_n)$ with $\omega_n = n\pi c/L$; finite sums of them solve the problem with finite-sum initial data, and d'Alembert's formula with odd periodic extensions solves it for regular data.

Let $c,L>0$ and $\omega_n = n\pi c/L$.

1. **Modes.** A product solution $u = X(x)T(t)\not\equiv0$ of $u_{tt} = c^2u_{xx}$ on $(0,L)\times\mathbb R$, with $X\in C^2[0,L]$, $T\in C^2(\mathbb R)$ and $u(0,t) = u(L,t) = 0$, has $X(x) = \sin(n\pi x/L)$ up to a nonzero factor for some integer $n\ge1$, and $T'' = -\omega_n^2T$.

2. **Finite superposition.** If $f(x) = \sum_{n=1}^Na_n\sin(n\pi x/L)$ and $g(x) = \sum_{n=1}^Nb_n\sin(n\pi x/L)$ for real $a_n,b_n$ and some $N\ge1$, then

    $$u(x,t) = \sum_{n=1}^N\left(a_n\cos\omega_nt + \frac{b_n}{\omega_n}\sin\omega_nt\right)\sin\frac{n\pi x}{L}$$

    is a $C^\infty$ solution with $u(0,t) = u(L,t) = 0$, $u(x,0) = f(x)$ and $u_t(x,0) = g(x)$.

3. **d'Alembert's formula.** Let $f\in C^2[0,L]$ with $f(0) = f(L) = f''(0) = f''(L) = 0$ and $g\in C^1[0,L]$ with $g(0) = g(L) = 0$, and let $F$ and $G$ be their odd $2L$-periodic extensions to $\mathbb R$; these conditions make $F\in C^2(\mathbb R)$ and $G\in C^1(\mathbb R)$. Then

    $$u(x,t) = \frac{F(x-ct)+F(x+ct)}{2} + \frac1{2c}\int_{x-ct}^{x+ct}G(s)\,ds$$

    is a $C^2$ solution on $[0,L]\times\mathbb R$ with fixed ends and initial data $f$, $g$: a sum of two waves travelling in opposite directions, reflected at each end with a change of sign.

**Scope.** This page does not state that every solution is the full sine series $\sum_{n\ge1}$ of the same form, nor its convergence, uniqueness among $C^2$ solutions, or the conservation of energy; those claims are held back until a source stating them with their regularity hypotheses is cited.

## Depends on

None.

## Proof depends on

- [The travelling wave solves the wave equation](../travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md)

## Expansion

Part 1: separation gives $X''/X = T''/(c^2T)$, a constant, and the boundary conditions leave the Dirichlet eigenfunctions $\sin(n\pi x/L)$. Part 2: each term solves the equation and vanishes at both ends, and the sums are finite. Part 3: $F$ is odd and $2L$-periodic, so $F'$ is even and continuous and $F''$ is odd, which is continuous at $0$ and $L$ exactly when $f''(0) = f''(L) = 0$; likewise $G$ is continuous iff $g(0) = g(L) = 0$. Differentiating the formula gives the equation and the initial data. The odd periodic extensions are odd about each endpoint. At $x=0$ or $x=L$, the two values of $F$ cancel, and the integral of $G$ over the interval symmetric about that endpoint vanishes. This gives the fixed-end conditions; the formula is a sum of [travelling waves](../travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md) of speed $c$. A future page on the full expansion needs, from a cited source: the uniform convergence of the sine series of $F$ and $G$ under these hypotheses, the identification of the series with the formula of part 3, and uniqueness, for instance from energy conservation for the difference of two solutions.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 49-1 and 49-2: [Chapter 49](https://www.feynmanlectures.caltech.edu/I_49.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 50-2: [Chapter 50](https://www.feynmanlectures.caltech.edu/I_50.html).
- J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, open textbook, §4.8.2, Eq. (4.17), [author’s online section](https://www.jirka.org/diffyqs/html/dalemb_section.html#dalemb_form) ([edition page, version 6.11](https://www.jirka.org/diffyqs/)); it gives the formula with the odd periodic extensions $F$, $G$ for the fixed-end problem and checks the equation, the initial conditions and the boundary conditions, assuming $F$ differentiable.
