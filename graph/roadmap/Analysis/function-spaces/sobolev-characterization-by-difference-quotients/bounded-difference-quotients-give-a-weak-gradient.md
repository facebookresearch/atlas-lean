# Bounded difference quotients give a weak gradient

Let $1<p<\infty$ and $u\in L^p(\mathbb R^n)$ be real. Suppose that some finite $A\ge0$ satisfies

$$
\|D^h u\|_{L^p(\mathbb R^n;\mathbb R^n)}\le A\qquad \text{for every real }h\ne0.
$$

Then $u\in W^{1,p}(\mathbb R^n)$ and $\|\nabla u\|_{L^p(\mathbb R^n;\mathbb R^n)}\le A$. Here $D^h u$ collects the coordinate quotients, while $\nabla u$ collects the weak derivatives. The bound applies to the Euclidean length of the whole vector on both sides, with no new dimensional factor in the conclusion.

## Depends on

- [Coordinate difference quotients on an open set](coordinate-difference-quotients-on-an-open-set.md): the vector is formed from one quotient for each coordinate, with denominator $h$.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-sobolev-wk.md): first-order Sobolev membership on the whole space requires the function and its first weak derivatives in $L^p$.
- [Weak derivative](../sobolev-embedding-theorem/is-weak-deriv.md): the gradient must represent differentiation against every smooth compactly supported test function.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use Lebesgue measure and the Euclidean length in the vector-valued norm.

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): on each ball $B(0,i)$ use bounded-sequence weak compactness with $k=0$, i.e. scalar $L^p$, for the components of $D^{-h}u$ along steps tending to zero. Finitely many successive extractions give a common subsequence and weak convergence of the vector (a continuous linear functional splits into its coordinate functionals).
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md): for a test function $\varphi$ compactly supported in the ball, translation gives $\int uD^h_j\varphi=-\int (D^{-h}_ju)\varphi$ for sufficiently small steps.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): difference quotients of the smooth test function are uniformly bounded by its first derivative and supported in a fixed compact neighborhood for small steps.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $p>1$ the smooth compactly supported test function belongs to the conjugate space $L^{p/(p-1)}$, so the integral pairing used to test weak convergence is continuous.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $u$ is integrable on the fixed compact neighborhood. The bounded difference quotients of the test function converge pointwise to its derivative, so the left integral converges to $\int u\,\partial_j\varphi$; the weak limit on the right therefore represents the weak partial derivative.
- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): apply weak lower semicontinuity in the vector-valued space on the ball to retain the single bound $A$, rather than bounding the components separately.
- [Standard Friedrichs mollifier on Euclidean space](../sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): on an overlap ball $B(0,R)$ let $w$ be the difference of two proposed components. For $0<r<R$, the smooth bump $\eta_r$ is positive on $B(0,r)$ and its support is compact in $B(0,R)$. The zero extension $v$ of $\eta_r w$ belongs to $L^p(\mathbb R^n)$ and pairs to zero with every global smooth compactly supported test, since multiplying that test by $\eta_r$ gives a test on the overlap.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): use density with the conjugate exponent $p'=p/(p-1)$. By Hölder, the zero pairing with $v$ extends to $\operatorname{sgn}(v)|v|^{p-1}\in L^{p'}$, giving $\int|v|^p=0$. Let $r$ increase to $R$ through a sequence; the components agree almost everywhere on the overlap.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): the local weak derivatives agree almost everywhere on nested balls by uniqueness against test functions. Extend each local gradient by zero; their almost-everywhere limit is a global weak gradient with norm at most $A$. Every compactly supported global test lies in some exhaustion ball, so the glued components satisfy the global weak-derivative identity.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §2.5, “Difference quotients”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=55), Department of Mathematics, Aalto University, 2026, Theorem 2.32(3), printed p. 52, using the weak-limit argument on pp. 53–54 and the exhaustion on p. 54; Remark 1.9(3), pp. 5–6, and the calculation on p. 53 use Euclidean length. Section 2.3, pp. 36, 40–41, uses a componentwise product norm for its weak-compactness argument. For the Euclidean norm used here, the same bound follows by weak lower semicontinuity in that norm, as explained above. For uniqueness of local weak derivatives and separation by compactly supported smooth tests, see §1.1, Lemma 1.4 and Corollary 1.6, pp. 3–4.
- For uniqueness on open balls at the Mathlib pin: [vanishing against smooth compactly supported tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean#L205 "IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero") applied to the difference of two local weak derivatives.
