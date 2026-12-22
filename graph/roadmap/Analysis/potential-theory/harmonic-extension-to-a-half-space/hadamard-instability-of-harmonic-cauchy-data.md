# Hadamard instability of harmonic Cauchy data

For each positive integer $j$, the function

$$
u_j(x,y)=j^{-2}\sin(jx)\sinh(jy)
$$

is harmonic on the upper half-plane $y>0$. Its Cauchy data on $y=0$ are its value $u_j(x,0)=0$ and its inward derivative $\partial_y u_j(x,0)=j^{-1}\sin(jx)$. These data tend uniformly to zero. Yet on every fixed line at height $b>0$,

$$
\sup_{x\in\mathbb R}|u_j(x,b)|=j^{-2}\sinh(jb)\longrightarrow+\infty.
$$

Thus even arbitrarily close to the boundary, uniform smallness of the two traces does not control the solution uniformly. The supremum on the line matters: the values at $x=0$, for example, are always zero.

The same modes give a wave-equation example. In spatial dimension $n\ge2$, put $U_j(x,t)=u_j(x_1,x_2)$, independent of $t$ and of the remaining spatial coordinates. Then $\partial_t^2 U_j-\sum_{i=1}^n\partial_{x_i}^2 U_j=0$ on $\mathbb R^n\times(0,\infty)$. Its value and $x_2$ derivative on $x_2=0$ tend uniformly to zero, but the same divergence holds at each fixed $x_2=b>0$. These are data on a spatial hyperplane for all positive times, not displacement and velocity at time zero.

## Depends on

- [Complex hyperbolic sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Complex sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)
- [The Euclidean plane](r2.md): the upper half-plane consists of the pairs $(x,y)$ with $y>0$.
- [Laplacian](../../../Biology/pattern-formation/chemotaxis-aggregation-and-swarming/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/laplacian.md): harmonic means that the sum of the two pure spatial second derivatives is zero.
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): the second trace is the derivative in the increasing $y$ direction, evaluated at the boundary using the displayed smooth formula.
- [Extended supremum norm on a set](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): measure each trace on the whole boundary line with this norm. The value trace has norm zero and the inward derivative trace has norm $1/j$; the solution norm on the line $y=b$ is the supremum displayed above.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): rescaling the independent variable by $1/\pi$ and dividing by $\sqrt{2}$ gives $(\sin(jx))^{\prime\prime}=-j^2\sin(jx)$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the hyperbolic factor has first derivative $j\cosh(jy)$ and second derivative $j^2\sinh(jy)$, so the spatial terms cancel; the constant time extension adds no second derivative.
- [Explicit exponential bound on a fixed power](../../inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/pow-le-nat-ceil-mul-exp.md): with power two and rate $b/2$, $j^2\le C_b e^{jb/2}$, so the positive exponential in $\sinh(jb)=(e^{jb}-e^{-jb})/2$ dominates $j^2$. At $x=\pi/(2j)$ the sine attains one.

## Sources

- Juha Kinnunen, [*Partial Differential Equations*, §4.10, Example 4.55](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=137), Department of Mathematics, Aalto University, 2025, printed p. 134 (harmonic Cauchy data); [§6.2, Example 6.10](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=176), printed pp. 173–174 (time-independent extension).
- Pinned Mathlib: [derivative of the real hyperbolic sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L311 "Real.hasDerivAt_sinh") and [derivative of the real hyperbolic cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L352 "Real.hasDerivAt_cosh") give the two differentiations in the normal coordinate; [absolute bound for the real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L676 "Real.abs_sin_le_one") and [value at a right angle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L455 "Real.sin_pi_div_two") give the line supremum.

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](../../operator-theory/compact-and-fredholm/ill-posed-problems-and-regularization/ill-posed-equations-and-spectral-regularization/hadamard-well-posed-operator-equation.md): the example exhibits failure of continuous dependence, not failure of existence for the displayed data.
- [Decay of bounded harmonic extensions of Schwartz data in a half-space](exists-abs-le-inv-one-add-abs-of-harmoni.md): that decay estimate assumes a bounded harmonic extension and boundary values alone.
- [Finite speed of propagation and domain of dependence for the wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md): finite propagation concerns wave data on the initial time slice, not the lateral traces used here.
