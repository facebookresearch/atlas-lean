# Local polynomial approximation of smooth CR functions

**Theorem (Baouendi–Trèves).** Let $n\ge 1$ be an integer, let $M\subseteq\mathbb C^n$ be a smooth real hypersurface, and fix $p\in M$. Write $z=(z_1,\ldots,z_n)$ for the holomorphic coordinates of $\mathbb C^n$. A smooth function $f:M\to\mathbb C$ is CR if, for every $q\in M$ and every $X$ in the real tangent space $T_qM$ with $iX\in T_qM$, its differential $df_q:T_qM\to\mathbb C$ satisfies

$$
df_q(X)+i\,df_q(iX)=0.
$$

There is a compact set $K\subseteq M$ containing a relatively open neighborhood of $p$ in $M$ such that every smooth CR function $f:M\to\mathbb C$ admits a sequence $(P_j)_{j=1}^{\infty}$ of complex polynomials in $z_1,\ldots,z_n$ alone with

$$
\lim_{j\to\infty}\sup_{z\in K}|P_j(z)-f(z)|=0.
$$

The sequence may depend on $f$; the compact patch $K$ does not.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Bar Deriv Along](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): use the differential on $M$ in the displayed condition, not an ambient extension of $f$.

## Proof depends on

None.

## Expansion

Evaluate the complex Gaussian matrix integral with its determinant factor, and establish the exterior-derivative identity for smooth CR data multiplied by the wedge of the holomorphic coordinate differentials. Use a local graph parametrization and a smooth cutoff to construct the compact patch and the Gaussian integrals. Apply Stokes’ theorem on the cylinder to compare the integrals on its two ends and prove that the cutoff error tends uniformly to zero. Establish uniform convergence of the Gaussian-mollified entire functions on the compact patch, then obtain holomorphic polynomials by truncating their Taylor series.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.3, Theorem 3.3.1 and the paragraph immediately following it, p. 117; §3.2, Definition 3.2.3, p. 111. For the proof roadmap, see §3.3, Lemma 3.3.4, pp. 118–119; Lemma 3.3.5, pp. 119–120; the local graph, cutoff, and Stokes comparison through equation (3.1), pp. 120–122; Claim 3.3.6, pp. 122–123; and the uniform approximation and Taylor truncation at the end of the proof, pp. 124–125.
