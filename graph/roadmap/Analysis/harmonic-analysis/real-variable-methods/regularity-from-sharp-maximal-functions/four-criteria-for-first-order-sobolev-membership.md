# Four criteria for first-order Sobolev membership

Fix $1<p<\infty$ and a real measurable function $u$ on $\mathbb R^n$. The following conditions are equivalent, with $L^p$ taken for Lebesgue measure:

1. $u\in W^{1,p}(\mathbb R^n)$.
2. $u\in L^p(\mathbb R^n)$ and there are a nonnegative $g\in L^p(\mathbb R^n)$ and a null set $E$ such that for all distinct points $x,y$ outside $E$, the estimate $|u(x)-u(y)|\le |x-y|\bigl(g(x)+g(y)\bigr)$ holds.
3. $u\in L^p(\mathbb R^n)$ and there are a nonnegative $g\in L^p(\mathbb R^n)$ and a finite constant $C$ such that for every ball $B=B(x,r)$ of positive radius, its mean oscillation satisfies $|B|^{-1}\int_B |u-u_B|\,dz\le Cr\,|B|^{-1}\int_B g\,dz$.
4. Both $u$ and $u^{\#}_1$ are in $L^p(\mathbb R^n)$.

Here $u_B$ is the average of $u$ on $B$. The witnesses $g$ in the two conditions are existential and need not be the same function.

## Depends on

- [Fractional sharp maximal function](fractional-sharp-maximal-function.md): the oscillation is computed about the mean of the function over each ball.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the first condition requires weak first derivatives in $L^p$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the function, witnesses and sharp function are tested in the indicated Lebesgue space.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): a single exceptional set is allowed in the pointwise condition.

## Proof depends on

- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): on each bounded ball, $u$ and its weak gradient are integrable under condition 1.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): use exponent one on the unit ball and pull back $u$ by $z\mapsto x+rz$. This bounds the mean oscillation on $B(x,r)$ by $C(n)r$ times the mean of $|\nabla u|$ there. Consequently $u^{\#}_1\le C(n)M(|\nabla u|)$; Lemma 5.48 gives condition 2 with this maximal majorant as witness once the strong maximal inequality is applied.
- [Two-point bound from local mean oscillations](two-point-bound-from-local-mean-oscillations.md): with $\beta=1$, the global sharp function controls a two-point difference outside a single null set.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): integrating the two-point estimate twice over one ball bounds its mean oscillation by four times its radius times the mean of the witness.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): Additional measurability justification: for fixed $r>0$ the signed mean and the mean absolute oscillation depend continuously on the center. Indeed, for centers tending to $x$, the ball indicators converge off the null sphere about $x$; all balls lie eventually in one compact ball where $|u|$ is integrable. The means converge first, and their local bound then dominates the absolute-deviation integrands by $|u|$ plus a constant on that ball. Thus the supremum of the scaled oscillations is lower semicontinuous and measurable. The source then uses $u_1^\#\le CMg$ and the strong maximal inequality.
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): Lebesgue measure on the additive group is translation invariant, so translating the witness does not change its norm and a translated exceptional set remains null.
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md): for each fixed $h$, the two-point estimate gives $\|u(\cdot+h)-u\|_p\le2|h|\,\|g\|_p$.
- [Bounded difference quotients give a weak gradient](../../../function-spaces/sobolev-characterization-by-difference-quotients/bounded-difference-quotients-give-a-weak-gradient.md): for each real $h\ne0$ the coordinate translates give $\|D^h_ju\|_p\le2\|g\|_p$, so $\|D^hu\|_{L^p(\mathbb R^n;\mathbb R^n)}\le2n\|g\|_p$ and the whole-space converse gives condition 1.

## Expansion

- Prove that for $1<p<\infty$ there is a constant $c=c(n,p)$ with $\|Mf\|_{L^p(\mathbb R^n)}\le c\,\|f\|_{L^p(\mathbb R^n)}$ for every $f\in L^p(\mathbb R^n)$, where $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f|\,dy$ is the centered Hardy–Littlewood maximal function (stated without proof in Kinnunen, 2026, Section 5.1, Definition 5.1 and Theorem 5.3(2), pp. 121–122).
- Prove that for $1<p<\infty$, every real $u\in L^p(\mathbb R^n)$ for which some finite $A\ge0$ satisfies $\|D^h u\|_{L^p(\mathbb R^n;\mathbb R^n)}\le A$ for every real $h\ne0$, where $D^h u=(D^h_1u,\dots,D^h_nu)$ and $D^h_ju(x)=(u(x+he_j)-u(x))/h$, belongs to $W^{1,p}(\mathbb R^n)$ and satisfies $\|\nabla u\|_{L^p(\mathbb R^n;\mathbb R^n)}\le A$ ([Bounded difference quotients give a weak gradient](../../../function-spaces/sobolev-characterization-by-difference-quotients/bounded-difference-quotients-give-a-weak-gradient.md)).

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.5, “Pointwise estimates”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=154), Department of Mathematics, Aalto University, 2026, §5.5, Theorem 5.57, pp. 151–152, including the four implications for $1<p<\infty$; §5.4, Theorem 5.37, pp. 144–145, for the pointwise forward estimate, or (5.52) and Corollary 5.53 at $\alpha=0$, p. 150. The fixed-radius continuity argument for measurability is supplied here.
