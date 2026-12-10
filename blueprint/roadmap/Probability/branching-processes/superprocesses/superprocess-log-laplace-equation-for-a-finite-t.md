# Log-Laplace equation for the finite-type superprocess limit of critical binary branching

Let $E=\{1,\ldots,d\}$ with $d\ge1$, let $A=(a_{ij})$ be a rate matrix acting by $(Af)_i=\sum_j a_{ij}f_j$, and fix $\gamma>0$. Particles act independently. Each has mass $1/N$, migrates according to $A$, and, at rate $N\gamma$, dies or splits into two particles of its own type with equal probabilities. Write $X^N_t$ for the vector of masses by type. Assume $X^N_0\to\mu$ deterministically and, on every finite time interval, the vector processes satisfy compact containment and are C-tight in the Skorokhod space.

Every subsequential limit in law $X$ has continuous paths, starts at $\mu$, and satisfies, for $f\in[0,\infty)^E$ and $t\ge0$,

$$
\mathbb E_\mu[e^{-\langle f,X_t\rangle}]=e^{-\langle u_t,\mu\rangle},\qquad
\dot u_t=Au_t-\tfrac{\gamma}{2}u_t^2,\qquad u_0=f .
$$

Here $\langle f,x\rangle=\sum_i f_ix_i$, the square is coordinatewise, and $u$ is the unique global nonnegative solution. Thus all subsequential limits have the same one-time marginals. They solve the martingale problem on $F_h(x)=e^{-\langle h,x\rangle}$, $h\in(0,\infty)^E$, for the diffusion operator

$$
\mathcal L F(x)=\sum_i x_i\left(\tfrac{\gamma}{2}\,\partial_i^2 F(x)+\sum_j a_{ij}\,\partial_j F(x)\right).
$$

## Proof

For each strictly positive $h$, the particle generator on $F_h$ converges uniformly on the mass lattices to the bounded continuous function $\mathcal LF_h$. Along a subsequence with continuous limit, the fixed-time evaluations and the integral of this limiting generator converge in law. Test a compensated increment against bounded continuous functions of finitely many earlier positions: uniform boundedness passes its zero mean to the limit, and a monotone class gives the martingale property in the natural filtration. This argument uses bounded exponentials, not compactly supported tests. The Riccati solution and the backward exponential martingale now give the displayed transform; Laplace transforms determine probability laws on the nonnegative orthant.

For constant data $f=\lambda\mathbf1$, $\lambda\ge0$, the zero row sums of $A$ give $u_t=\lambda\mathbf1/(1+\gamma\lambda t/2)$. Thus the transform of the total mass $\sum_i X_t(i)$ agrees with that of critical Feller branching started at $\sum_i\mu_i$.

## Depends on

- [Finite-state rate matrices](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Compact containment in the Skorokhod space](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)
- [C-tightness and continuous limit points](../../convergence-of-measures/skorokhod-space/c-tightness-criterion.md)
- [The martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [The multitype diffusion generator](generator.md)
- [The exponential Laplace test](laplace-test.md)

## Proof depends on

- [Convergence of the branching–migration generator on exponentials](branching-migration-generator-convergence.md)
- [Global solution of the finite-type branching Riccati equation](finite-type-riccati-global-solution.md)
- [The backward exponential martingale for finite-type branching](backward-exponential-martingale.md)
- [Skorokhod representation theorem](../../convergence-of-measures/skorokhod-representation-theorem/skorokhod-representation.md)
- [The Laplace transform of the one-type Feller transition kernel](../feller-branching-diffusion/integral-exp-neg-mul-transition-kernel.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, ch. 9, §4, (4.29)–(4.43), especially Theorem 4.3 and its binary example in Remark 4.4, <https://www.cmat.edu.uy/~mordecki/digital-library/Ethier-Kurtz-Markov-Processes-Characterization-and-Convergence(2005).pdf> (finite type space, fixed motion $A$, replacement rate $N\gamma$ and offspring generating function $(1+z^2)/2$).
- K. Fleischmann and J. M. Swart, [*Trimmed trees and embedded particle systems*](https://arxiv.org/pdf/math/0410113), §1, (1.7)–(1.8), and §2.3.1, Lemmas 25–26 (log-Laplace equation with activity $\gamma/2$ and zero growth).
- E. Perkins, [*Dawson–Watanabe Superprocesses and Measure-valued Diffusions*](https://personal.math.ubc.ca/~perkins/stflour.pdf), §II.5, Lemma II.5.9, Proposition II.5.10 and (II.5.10)–(II.5.11) (determination of the law, backward martingale and total mass).
