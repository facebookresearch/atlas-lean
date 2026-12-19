# Kennedy–Lieb Proof of the Peierls Dimerization Instability

For the half-filled Su–Schrieffer–Heeger ring with classical harmonic bonds, every minimum-energy configuration is either uniform or exactly dimerized, and when the number of sites is divisible by four it is always strictly dimerized.

Let $N \ge 2$ and consider a ring of $2N$ sites, with indices taken modulo $2N$. For a bond configuration $t = (t_1, \dots, t_{2N}) \in \mathbb{R}^{2N}$ let $T(t)$ be the real symmetric $2N \times 2N$ hopping matrix with $T_{j,j+1} = T_{j+1,j} = -t_j$ for $j = 1, \dots, 2N$ and all other entries zero, and let $\lvert T \rvert = (T^2)^{1/2}$. Fix a stiffness $\kappa > 0$ and a reference hopping $b > 0$, and define the Su–Schrieffer–Heeger (Peierls) energy

$$
E(t) = -\operatorname{Tr}\lvert T(t) \rvert + \frac{\kappa}{2}\sum_{j=1}^{2N} (t_j - b)^2 .
$$

Because the ring is bipartite, the spectrum of $T(t)$ is symmetric about $0$, so $-\operatorname{Tr}\lvert T(t)\rvert = 2\sum_{j=1}^{N}\lambda_j(T(t))$ with $\lambda_1 \le \dots \le \lambda_{2N}$ the eigenvalues; this is the ground-state energy of $2N$ noninteracting spin-$\tfrac12$ electrons (half filling). The quadratic term is the harmonic distortion energy for hopping amplitudes depending linearly on the bond lengths.

Then:

1. $E$ attains its minimum on $\mathbb{R}^{2N}$.
2. Every minimizer has period two: there are $\bar t, \delta \in \mathbb{R}$ with $t_j = \bar t + (-1)^j \delta$ for all $j$. The values of $\bar t$ and $\lvert \delta \rvert$ are the same for all minimizers, so the minimizers are exactly the dimerized configuration and its translate by one site (a single uniform configuration when $\delta = 0$).
3. If $N$ is even, that is $2N \equiv 0 \pmod 4$, then $\delta \ne 0$ for every $\kappa > 0$ and $b > 0$: the uniform ring is never a ground state.

## Context

The Peierls instability explains bond-length alternation in polyacetylene and conjugated polyenes and the dimerization of quasi-one-dimensional solids. Kennedy and Lieb showed that, for every coupling and every finite ring, the lattice distortion stops exactly at period two; for annulenes with $2N \equiv 2 \pmod 4$, such as benzene, the uniform structure can survive in small rings.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence follows from coercivity, since $\operatorname{Tr}\lvert T(t)\rvert \le 2\sum_j \lvert t_j \rvert$ grows linearly while the elastic term grows quadratically. The core of the proof is a trace inequality: Kennedy and Lieb bound $\operatorname{Tr}\lvert T(t)\rvert$ by its value at a period-two configuration built from the even and odd bonds of $t$, using that the bipartite structure gives $T$ an off-diagonal block form with block $S$ and $\operatorname{Tr}\lvert T\rvert = 2\operatorname{Tr}(S^{\top}S)^{1/2}$, together with a reflection-positivity argument; combined with convexity of the elastic term this reduces the minimization to two variables with equality only for period-two configurations. For $N$ even, the uniform ring has a doubly degenerate zero eigenvalue at half filling, and a perturbation $\delta$ lowers $-\operatorname{Tr}\lvert T\rvert$ by an amount linear in $\lvert\delta\rvert$, which beats the quadratic elastic cost. Prerequisites include the spectral calculus for $\lvert T\rvert$, the bipartite singular-value reduction, the Kennedy–Lieb trace inequality, and the explicit band formula $\pm\lvert t_{\mathrm{odd}} + t_{\mathrm{even}}e^{ip}\rvert$ for period-two rings.

## Sources

- [T. Kennedy, E. H. Lieb, Proof of the Peierls instability in one dimension, Phys. Rev. Lett. 59 (1987) 1309–1312](https://doi.org/10.1103/PhysRevLett.59.1309)
- [E. H. Lieb, B. Nachtergaele, Stability of the Peierls instability for ring-shaped molecules, Phys. Rev. B 51 (1995) 4777–4791](https://doi.org/10.1103/PhysRevB.51.4777)
