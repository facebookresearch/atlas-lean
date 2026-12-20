# Interval diffusions from discounted boundary response ratios

On a known interval $[L,R]$ consider $\mathcal A u=a(x)u''+b(x)u'-\kappa(x)u$ with real smooth coefficients, $a>0$ and $\kappa\ge0$ up to both endpoints. For a known discount $\lambda\ge0$ solve $(\mathcal A-\lambda)u=0$ with the two ordered pairs of Dirichlet values $(1,0)$ and $(0,1)$, obtaining $u_{L,\lambda}$ and $u_{R,\lambda}$. Only the **relative response profile**

$$s_\lambda(x)=\frac{u_{R,\lambda}(x)}{u_{L,\lambda}(x)+u_{R,\lambda}(x)}$$

is measured, on the same spatial coordinate at each discount. Neither individual response nor their sum is supplied. Fix two distinct discounts $0\le\lambda_1<\lambda_2$. Their two profiles determine $a$ uniquely but in general do not distinguish drift from killing.

**Range test.** For $i=1,2$ require smooth real $s_i$ on the closed interval with $s_i(L)=0$, $s_i(R)=1$ and $s_i'>0$ on the closed interval (one-sided endpoint derivatives). Form

$$V_i=-\tfrac12\left(\frac{s_i'''}{s_i'}-\frac32\left(\frac{s_i''}{s_i'}\right)^2\right),\qquad r_i=\sqrt{\frac{s_i'(L)}{s_i'(R)}}.$$

Require $V_2>V_1$ throughout, and $r_1=r_2=:r$. Define

$$a=\frac{\lambda_2-\lambda_1}{V_2-V_1},\qquad Q=V_1-\frac{\lambda_1}{a}.$$

The final test is that the **lowest Dirichlet eigenvalue** of $H_Q=-\partial_x^2+Q$ be strictly positive. These tests are necessary and sufficient; $Q$ itself need not be nonnegative pointwise.

**Every compatible model.** Solve $H_Qh_0=0$ with $h_0(L)=1,h_0(R)=r$. For any smooth real function $\nu\ge0$ on $[L,R]$, set

$$h=h_0+H_{Q,D}^{-1}\nu,\qquad b=2a\,h'/h,\qquad \kappa=a\nu/h,$$

where the inverse term has zero Dirichlet values. These functions $h$ are strictly positive and the formula parametrizes all matching coefficients, with no repeated parameter. All of them have the same relative profiles at **every** nonnegative discount. If zero killing is known, there is exactly one model. Alternatively, once the two ratios have been measured, one absolute profile of the sum, or of either response alone, at any one known nonnegative discount identifies the gauge $h$ and all coefficients. At a *single* discount the relative profile alone cannot determine $a$, even if killing is known to vanish.

## Depends on

- [Regular Sturm–Liouville equation](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md): the transformed equation in the proof is the scalar regular Sturm–Liouville equation with leading coefficient and weight one. The coefficient $a$ in the physical equation is in **nondivergence form**: it multiplies $u''$ rather than appearing in $(a u')'$. The discount is added to the killing, not to the drift. All equalities between measured functions refer to absolute spatial coordinates, with no freedom to relabel the endpoints.
- [Regular Sturm–Liouville operator with separated boundary conditions](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md): $H_Q$ is this operator on $[L,R]$ in the Dirichlet case, with angles $\alpha=\beta=0$, leading coefficient and weight $p=r=1$ and potential $q=Q$; its eigenvalues are the Dirichlet eigenvalues of the statement.
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md): orders these eigenvalues as $E_0<E_1<\cdots$, so the lowest Dirichlet eigenvalue is $E_0$.
- [Green kernel of the regular Sturm–Liouville resolvent](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/green-kernel-resolvent.md): at $z=0$, where the positivity test makes the boundary Wronskian nonzero, its kernel gives the zero-boundary inverse $H_{Q,D}^{-1}$ used to define $h$.

## Proof depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/quadratic-form-and-form-domain.md): start from a physical model and put $h(x)=\exp(\int_L^x b/(2a))$. Multiplying a solution by $h$ removes its first derivative: $v=hu$ solves $v''=V_\lambda v$ with $V_\lambda=Q+\lambda/a$ and $Q=h''/h+\kappa/a$. Conversely these relations imply the physical equation by direct differentiation. For a zero-boundary test $f$, integration by parts gives the Dirichlet form identity

$$\int_L^R(|f'|^2+Q|f|^2)\,dx=\int_L^R h^2|(f/h)'|^2\,dx+\int_L^R(\kappa/a)|f|^2\,dx.$$

The first term controls $\|f\|_2^2$: apply $|f(x)/h(x)|\le\sqrt{R-L}\,\|(f/h)'\|_2$ and the positive minimum and finite maximum of $h$. Thus the required Dirichlet eigenvalue is positive. Adding $\lambda/a\ge0$ preserves this property at each discount.
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md): strict positivity of the lowest Dirichlet eigenvalue yields the minimum principle needed here, even for sign-changing $Q$. For a smooth real $V$ with this property, the equation $-v''+Vv=g\ge0$ with nonnegative endpoint values has $v\ge0$: test with its negative part to bound the Dirichlet form of $v^-$ by zero. The positive eigenvalue bound applies to $H_0^1$ tests by approximation by smooth compactly supported tests; boundedness of $V$ makes the form continuous in $H^1$. Existence and uniqueness of the boundary solution follow from linear shooting: a nontrivial homogeneous solution vanishing at both ends would be a zero eigenfunction, so the free initial slope maps bijectively to the final boundary value. A nonzero homogeneous nonnegative solution cannot vanish in the interior: at such a minimum its slope vanishes, and uniqueness of Cauchy data would make it identically zero.

For $V=V_\lambda$ take solutions $v_L,v_R$ with endpoints $(1,0),(0,r)$, respectively, where $r=h(R)>0$. These are $h u_{L,\lambda},h u_{R,\lambda}$ for the physical model. The maximum principle gives positivity inside and $w=v_L+v_R>0$ also at the ends. The Wronskian $c=v_R'v_L-v_R v_L'$ is constant by the equation, and at $L$ it is $v_R'(L)>0$: nonnegativity gives a nonnegative derivative and a zero derivative there would force the zero solution. Accordingly $s=v_R/w$ has $s'=c/w^2>0$. The endpoint values of $w$ imply $r=\sqrt{s'(L)/s'(R)}$ and

$$w(x)=\sqrt{s'(L)/s'(x)},\qquad V_\lambda=w''/w=-\tfrac12\{s,x\},$$

where $\{s,x\}=s'''/s'-\tfrac32(s''/s')^2$ is the Schwarzian derivative. This proves the two computed $V_i$ and $r_i$ are necessary and fixes $a,Q$ by subtraction.

Conversely any $s_i$ satisfying the tests gives $w_i=\sqrt{s_i'(L)/s_i'}$, with endpoints $1,r$ and $w_i''=V_i w_i$. Since $(s_i'w_i^2)'=0$, the two functions $v_{R,i}=s_i w_i$ and $v_{L,i}=(1-s_i)w_i$ also solve $v''=V_i v$ and have the required ordered boundary values. Thus agreement of the endpoint derivative ratios is sufficient to match the common boundary normalization: there is no additional multiplicative constant to fit at the second discount.
- [Green kernel of the regular Sturm–Liouville resolvent](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/green-kernel-resolvent.md): with positive lowest Dirichlet eigenvalue, the inverse $H_{Q,D}^{-1}$ exists at zero; the minimum principle just proved makes it positivity preserving. Solve for $h_0$ by the same shooting argument; its positive endpoints and homogeneous equation make it strictly positive everywhere. For each smooth nonnegative $\nu$, the inverse term is smooth up to the boundary by the ODE and is nonnegative. Its addition preserves positivity and endpoint values. Now $H_Q h=\nu$ gives $h''/h+\kappa/a=Q$ with the stated $\kappa$. Dividing the two reconstructed pairs $v_{L,i},v_{R,i}$ by $h$ produces physical responses with the required endpoints and ratios. Conversely a matching physical model must produce the same $a,Q,r$; its normalized gauge satisfies $H_Qh=\kappa h/a=:\nu\ge0$. The zero-boundary inverse and uniqueness force $h=h_0+H_{Q,D}^{-1}\nu$. The normalization $h(L)=1$ makes the parametrization injective: $b$ fixes $h'/h$ and hence $h$, which fixes $\nu$. In particular there are infinitely many matching drift/killing pairs without an additional restriction.

At a new discount $\lambda\ge0$, solve $v''=(Q+\lambda/a)v$ at boundary values $(1,0)$ and $(0,r)$. The fraction obtained from these two solutions is completely determined and equals the physical fraction because their common divisor $h$ cancels. Knowing $\kappa=0$ imposes $\nu=0$, so $h=h_0$. Instead, given the absolute sum $U$ at this new or an old discount, divide the known positive transformed sum $w$ by $U$ to find $h$. For an individual absolute response use the corresponding $v/u$ on the open interval, where both are strictly positive; continuity gives the missing endpoint. These are disambiguations conditional on compatible data. An arbitrary extra measurement can be checked by requiring the recovered $h$ to be smooth positive with the two gauge boundary values and $H_Qh\ge0$.

For the one-discount counterexample fix $\lambda\ge0$ and $r=1$. Take any constant $A$ in $[1,2]$ as diffusivity, choose a fixed $V>\lambda$ and put $Q_A=V-\lambda/A>0$. With $m=(L+R)/2$ take $h_A=\cosh(\sqrt{Q_A}(x-m))/\cosh(\sqrt{Q_A}(R-L)/2)$. Its endpoint values are both one and $H_{Q_A}h_A=0$, hence $\kappa=0$ and $b_A=2A h_A'/h_A$. For the chosen discount every transformed equation is $v''=Vv$ with the same endpoint data. All the relative records coincide while the diffusivities differ. This holds also at zero discount and does not change the spatial or time units.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=249), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239, for the scalar second-order ODE, its homogeneous pair and Wronskian; (6.A.12)–(6.A.17), printed pp. 240–241, for the Dirichlet endpoint data, normalized solutions and the forward Green representation. The Schwarzian recovery, two-discount range and compatible gauges, prediction and disambiguation statements and one-discount counterexample are deductions here.
