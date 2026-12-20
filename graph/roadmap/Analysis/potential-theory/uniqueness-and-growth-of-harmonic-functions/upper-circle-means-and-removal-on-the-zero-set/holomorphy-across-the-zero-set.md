# Radó’s theorem on holomorphy across the zero set

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ continuous. If $f$ is holomorphic at every point of $U$ where $f$ is nonzero, then $f$ is holomorphic throughout $U$. No discreteness, area bound or prior description of the zero set is assumed.

## Depends on

- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Dirichlet problem on a disc](../../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): on a closed disc inside the domain, compare each real component with its Poisson extension from the circle.
- [Local circle submeans characterize extended-real subharmonicity](local-circle-submean-test.md): after rescaling $|f|<1$ on the closed disc, put $\log|f|=-\infty$ at zeros. The two barriers $t\log|f|\pm(Pu-u)$, with $t>0$ and $u=\operatorname{Re}f$, are harmonic off the zeros, upper semicontinuous everywhere, and have automatic submean inequalities at the zeros.
- [Linear combinations of harmonic functions are harmonic](../../harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): off the zero set, the Poisson extension, the real component and the log modulus are harmonic, so both signed barriers are harmonic there.
- [A subharmonic function attaining its global maximum on a domain is constant](attained-global-maximum.md): a positive value would give an attained positive maximum in the interior, by upper semicontinuity on the compact closed disc and nonpositive boundary values. Constancy in the interior would contradict upper semicontinuity at the boundary. Let $t\downarrow0$ only where $f\ne0$.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): the equality extends by continuity to the relative boundary of the zero set; on each component of its interior the difference is harmonic with zero boundary data, so also vanishes. This is the bounded-domain uniqueness statement of Proposition 7.2.1 (p. 171), whose proof invokes the boundary maximum principle posed in Exercise 7.1.11 (p. 170).
- [Harmonic functions on simply connected domains are real parts](../../exists-differentiable-on-re-eq-of-harmon.md): after applying the same argument to the imaginary part, choose a harmonic conjugate of the real part on the disc; normalize it at a point where $f\ne0$.
- [A holomorphic function with holomorphic conjugate is constant](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/exists-eq-on-const-of-differentiable-on.md): on the connected nonzero component containing that point, the difference of the two holomorphic functions has purely imaginary values, so its conjugate is its negative and it is constant. Agreement at the chosen point makes the constant zero.
- [A harmonic function vanishing on a set of positive measure is zero](../eq-zero-of-harmonic-on-nhd-of-vanishing.md): Lebl uses only the nonempty-open-set identity theorem (Theorem 7.1.10, p. 169) on the disc. The linked result also allows positive-measure sets that are not open.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.4.2, Theorem 7.4.8 and proof, p. 193; Figure 7.8, p. 194; Proposition 7.1.2, p. 166 (existence), Proposition 7.1.6, p. 167 (uniqueness up to a real constant on a domain), Proposition 7.1.7, p. 168 (its proof is posed as Exercise 7.1.1 on that page) and Theorem 7.1.10, p. 169. For the local logarithmic input, pinned Mathlib proves [harmonicity of the log norm away from zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Constructions.lean#L110 "AnalyticAt.harmonicAt_log_norm").
