# Finite-radius keyhole identity for Euler’s integral

Let $0<\alpha<1$ be real. On the slit plane $\mathbb C\setminus(-\infty,0]$, take $z^\alpha=\exp(\alpha\operatorname{Log}z)$ with $-\pi<\arg z<\pi$, and set $f_\alpha(z)=z^\alpha/[z(z-1)]$ for $z\ne1$. For $R>1$, integrate around the circle of radius $R$ from the lower bank of the slit to the upper bank, counterclockwise. Denote this integral by $A_\alpha(R)$; in the angular parameter it is

$$
A_\alpha(R)=i\int_{-\pi}^{\pi}\frac{R^\alpha e^{i\alpha\theta}}{Re^{i\theta}-1}\,d\theta.
$$

The endpoints of this parameter integral use the respective one-sided values, not a single value of $f_\alpha$ at $-R$. Then

$$
2i\sin(\pi\alpha)\int_0^R\frac{x^{\alpha-1}}{1+x}\,dx=2\pi i-A_\alpha(R).
$$

As $R\to\infty$ the arc contribution tends to zero, giving the ordinary convergent improper integral

$$
\int_0^\infty\frac{x^{\alpha-1}}{1+x}\,dx=\frac{\pi}{\sin(\pi\alpha)}.
$$

## Depends on

- [Real power of a real number](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the integration variable in the real power is positive.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the angular parameter runs from $-\pi$ to $\pi$; the real integrals are limits from positive lower endpoints.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): on the two banks at $-x$, $x>0$, the arguments tend to $\pi$ and $-\pi$, giving the factors $e^{i\pi\alpha}$ and $e^{-i\pi\alpha}$.
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): before the contour approaches the slit, it encloses $1$ once and excludes $0$; the residue at $1$ is $1$.
- [The divided differences of a holomorphic function are holomorphic](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md), [Residue sub inv](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-sub-inv.md), [The residue is additive](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-add.md) and [Residue eq zero of eventually differentiable At](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-eq-zero-of-eventually-differenti.md): near $1$ write $h(z)=z^\alpha/z$, so $h(1)=1$. Subtracting $1/(z-1)$ from $f_\alpha$ leaves the divided difference of $h$ at $1$, which extends holomorphically there.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): extend each offset-bank integrand by zero for $0<x<\eta$. Its modulus on $(0,R)$ is bounded by $x^{\alpha-1}/(1+x)$, and for each $x>0$ the indicated bank value is its limit. For the moving outer arc put $r_\eta=\sqrt{R^2+\eta^2}$, parametrize by angle and extend by zero outside $[-\theta_\eta,\theta_\eta]$ in $[-\pi,\pi]$. Its angular integrand tends almost everywhere to the one defining $A_\alpha(R)$ and is bounded by $(R^2+1)^{\alpha/2}/(R-1)$ for $0<\eta<1$.
- [ML estimate for contour integrals](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the small arc contribution vanishes as its radius tends to zero; on the outer arc the bound is $2\pi R^\alpha/(R-1)$, which tends to zero since $\alpha<1$.
- [Comparison test for improper integrals](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/improper-integral-comparison-test.md): near zero the bank majorant is at most $x^{\alpha-1}$, whose integral from $0$ to $1$ is $1/\alpha$; on $[1,\infty)$ it is at most $x^{\alpha-2}$, whose tail integral is finite because $\alpha<1$.

## Expansion

- Prove that for $0<\sqrt2\,\eta<1<R$ the closed path formed by the segment from $-R+i\eta$ to $-\eta+i\eta$, the reverse of the arc $\alpha_\eta(t)=\sqrt2\,\eta e^{it}$ for $-\tfrac34\pi\le t\le\tfrac34\pi$, the reverse of the segment from $-R-i\eta$ to $-\eta-i\eta$, and the arc $\beta_{R,\eta}(t)=\sqrt{R^2+\eta^2}\,e^{it}$ for $-\theta_\eta\le t\le\theta_\eta$ has winding number $1$ about $1$ (used without proof in Wilkins, 2008, §8, final example, pp. 84–85).

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§8, “Applications of Cauchy’s Residue Theorem,” final example](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S8_0708.pdf#page=5), printed pp. 84–86: choice of branch and pole on p. 84, indented contour on p. 85, difference of boundary values and the finite- and infinite-radius formulas on p. 86.
- Pinned Mathlib: the [lower-bank argument limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L637 "Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero") and [upper-bank argument limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L671 "Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero") distinguish the two approaches to the cut.

## Related topics

- [The beta integral in terms of the gamma function](../gamma-beta-relation.md): substituting $t=x/(1+x)$ in the infinite-radius integral gives the beta integral with parameters $\alpha$ and $1-\alpha$.
- [Euler's reflection for the stable index](../../../../Biology/cancer-genomics/driver-mutations-in-a-two-type-branching-process/mul-gamma-mul-gamma-one-sub-eq.md): the gamma reflection identity gives the same limiting value, but not the finite-radius arc term.
- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](../../../../Probability/stochastic-processes/singular-spdes/mild-and-variational-spdes/stochastic-convolution-and-factorization-method.md): its factorization uses the finite-interval beta identity with the same sine factor.
