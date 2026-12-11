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

- [Real power of a real number](../../elementary-transcendental-functions/real-powers/rpow.md): the integration variable in the real power is positive.
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the angular parameter runs from $-\pi$ to $\pi$; the real integrals are limits from positive lower endpoints.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../elementary-transcendental-functions/principal-logarithm-holomorphic.md): on the two banks at $-x$, $x>0$, the arguments tend to $\pi$ and $-\pi$, giving the factors $e^{i\pi\alpha}$ and $e^{-i\pi\alpha}$.
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): before the contour approaches the slit, it encloses $1$ once and excludes $0$; the residue at $1$ is $1$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on each horizontal bank at height $\pm\eta$, the integrand at $-x\pm i\eta$ for $\eta\le x\le R$ is bounded in modulus by $x^{\alpha-1}/(1+x)$. This bound is integrable at zero and permits passage to the bank limits.
- [ML estimate for contour integrals](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the small arc contribution vanishes as its radius tends to zero; on the outer arc the bound is $2\pi R^\alpha/(R-1)$, which tends to zero since $\alpha<1$.

## Expansion

Attach the indented-contour decomposition and the limit from its two offset segments to the two banks of the slit in the final example of §8, printed pp. 85–86.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§8, “Applications of Cauchy’s Residue Theorem,” final example](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S8_0708.pdf#page=5), printed pp. 84–86: choice of branch and pole on p. 84, indented contour on p. 85, difference of boundary values and the finite- and infinite-radius formulas on p. 86.
- Pinned Mathlib: the [lower-bank argument limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L637) and [upper-bank argument limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L671) distinguish the two approaches to the cut.

## Related topics

- [The beta integral in terms of the gamma function](../gamma-beta-relation.md): substituting $t=x/(1+x)$ in the infinite-radius integral gives the beta integral with parameters $\alpha$ and $1-\alpha$.
- [Euler's reflection for the stable index](../../../../Biology/cancer-genomics/driver-mutations-in-a-two-type-branching-process/mul-gamma-mul-gamma-one-sub-eq.md): the gamma reflection identity gives the same limiting value, but not the finite-radius arc term.
- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](../../../../Probability/stochastic-processes/singular-spdes/mild-and-variational-spdes/stochastic-convolution-and-factorization-method.md): its factorization uses the finite-interval beta identity with the same sine factor.
