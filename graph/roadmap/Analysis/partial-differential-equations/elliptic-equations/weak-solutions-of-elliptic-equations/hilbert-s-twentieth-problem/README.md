# Hilbert's twentieth problem: the general problem of boundary values

Let $L$ be a smooth function on $\mathbb{R}^n$ that is uniformly convex, in the sense that its second derivative is bounded above and below, $\lambda |\xi|^2 \le \xi \cdot D^2 L(p)\, \xi \le \Lambda |\xi|^2$ for all $p$ and $\xi$ with constants $0 < \lambda \le \Lambda$, and let $\Omega$ be a bounded Lipschitz domain. Among the functions of the Sobolev space $H^1(\Omega)$ with given boundary values, the integral $\int_\Omega L(\nabla w)\, dx$ has exactly one minimizer, for all boundary values that some function of $H^1(\Omega)$ takes, and the minimizer is a weak solution of the Euler–Lagrange equation.

Hilbert asked: "Has not every regular variation problem a solution, provided certain assumptions regarding the given boundary conditions are satisfied (say that the functions concerned in these boundary conditions are continuous and have in sections one or more derivatives), and provided also if need be that the notion of a solution shall be suitably extended?" (Problem 20, p. 470). He expected the existence theorems to follow from "a general principle whose nature is indicated by Dirichlet's principle". The statement above is a standard modern reading: the general principle is the direct method of the calculus of variations, and the extended notion of solution is that of a weak solution in a Sobolev space. In this reading the answer is yes for integrands that are uniformly convex in the sense above; the upper bound keeps the integral finite on every function of $H^1(\Omega)$. Whether the weak solution is a solution in the classical sense is the question of regularity, which is Hilbert's nineteenth problem. For the potential equation on a bounded domain with continuous boundary values, the case Hilbert starts from, classical solutions exist for all boundary values exactly when every boundary point of the domain has a barrier, and on a disc the Poisson integral gives [the solution](../../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md).

## Idea

Dirichlet's principle finds the harmonic function with given boundary values as the function that makes the integral $\int |\nabla w|^2$ smallest. Riemann built his function theory on it. Weierstrass objected that an integral that is bounded below need not take a smallest value, and gave an example in which it does not. Hilbert rescued the principle around 1900 by proving, under conditions on the domain and the boundary values, that a smallest value is taken.

The direct method does this in general. Take functions $w_k$ with the given boundary values whose integrals approach the infimum. Show that a subsequence converges in some sense, and that the integral of the limit is at most the limit of the integrals. Convexity of the integrand in the gradient gives the second step, and the first step works if convergence is understood weakly and the limit is sought in a space that is complete for it. This is why the notion of solution has to be extended: the limit of smooth functions $w_k$ is in general only a function with square integrable weak derivatives. For the energy $\tfrac12 \int |\nabla w|^2 - \int f w$ on functions that vanish on the boundary, two statements carry this out: [Dirichlet's principle](../is-min-on-energy-iff.md), by which the minimizers are the weak solutions, and the [existence and uniqueness of weak solutions of the Dirichlet problem for Poisson's equation](../exists-unique-weak-solution-poisson.md). Without convexity the conclusion fails: to minimize $\int_{-1}^{1} (w'^2 - 1)^2\, dx$ with boundary values $0$, a function must have slope $\pm 1$ almost everywhere. Every sawtooth function with these slopes is a minimizer, so the minimizers are far from unique, and none of them is smooth.

## Statements

- [Existence and uniqueness of minimizers of uniformly convex integrals](existence-of-minimizers.md)
- [Solvability of the Dirichlet problem for harmonic functions](dirichlet-problem-for-harmonic-functions.md): the classical problem for the potential equation on a bounded domain with continuous boundary values, solvable exactly when every boundary point has a barrier

## In Mathlib

- [A lower semicontinuous function on a compact set takes its minimum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Basic.lean#L77 "LowerSemicontinuousOn.exists_isMinOn")
- [Convex functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Function.lean#L54 "ConvexOn")
- [Strongly convex functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Strong.lean#L117 "StrongConvexOn")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 20, p. 470. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- D. Hilbert, *Über das Dirichletsche Prinzip*, Math. Ann. 59 (1904), 161–186.
- X. Fernández-Real and X. Ros-Oton, *Regularity Theory for Elliptic PDE*, Zurich Lectures in Advanced Mathematics 28, EMS Press, 2022, Sections 1.2 and 3.2 (read in arXiv:2301.01564v1).
- S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Graduate Texts in Mathematics 137, Springer, 2001, Chapter 11.
- J. Serrin, *The solvability of boundary value problems (Hilbert's problem 19)*, pp. 507–524, and E. Bombieri, *Variational problems and elliptic equations (Hilbert's problem 20)*, pp. 525–535, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976; the volume's surveys of problems 19 and 20, with the titles and problem numbers as its record gives them.
