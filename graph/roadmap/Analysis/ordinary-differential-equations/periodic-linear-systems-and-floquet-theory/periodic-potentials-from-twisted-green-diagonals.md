# Periodic potentials from twisted Green diagonals

Fix a cell length $L>0$ and a real energy $E$. For a real continuous $L$-periodic potential $q$, let $H_\theta=-d^2/dx^2+q$ on $L^2(0,L;dx)$ with twist $u(L)=e^{i\theta}u(0)$, $u'(L)=e^{i\theta}u'(0)$. Assume throughout that $E<\lambda_0(q)$, the bottom of the **periodic** problem ($\theta=0$), not merely that $E$ is in one twisted resolvent set. The measured function $g(x)$ is the diagonal of the continuous kernel of $(H_\theta-E)^{-1}$ relative to ordinary $dx$; its absolute scale and spatial coordinate are known.

**Known twist.** The exact range is the set of strictly positive real $C^2$, $L$-periodic functions $g$ for which

$$J=\int_0^L\frac{dx}{2g(x)}>1-\cos\theta.$$

There is a unique $\gamma>0$ satisfying

$$J=\gamma\frac{\cosh\gamma-\cos\theta}{\sinh\gamma}.$$

The Floquet multipliers at $E$ are $e^{\pm\gamma}$, so the positive exponent *per unit length* is $\gamma/L$. Set $k=\gamma/J$, $a=g/k$ and $h(x)=\int_0^x (2a(t))^{-1}dt$ on the line. There is exactly one potential for these data:

$$q(x)=E+\frac{(\sqrt g)''(x)}{\sqrt{g(x)}}+\frac{k^2}{4g(x)^2}.$$

In fact at this energy the full kernel for **any** phase $\alpha$ is determined. For $0\le x,y\le L$ it is

$$K_\alpha(x,y)=\sqrt{a(x)a(y)}\sum_{j\in\mathbb Z}e^{ij\alpha}\exp\!\big(-|h(x)-h(y)-j\gamma|\big).$$

**Unknown twist.** For one positive $C^2$ periodic record, all partners are given by the same formula, one potential for each $c\in[-1,1]$ with $1-c<J$, using $c$ in place of $\cos\theta$. Distinct admissible $c$ give distinct potentials. The phases for a given $c$ differ only by sign modulo $2\pi$.

Two labeled diagonals $g_0,g_1$, taken at the same energy for multipliers $e^{i\theta}$ and $-e^{i\theta}$ (phases $\theta,\theta+\pi$), resolve that continuous ambiguity. Require that both profiles be strictly positive and $C^2$ periodic and that their ratio be constant. Write $J_i=\int_0^L(2g_i)^{-1}dx$. The remaining necessary and sufficient conditions are

$$\frac{J_0+J_1}{2}>1,\qquad |c|\le1,\quad c=\frac{(J_1-J_0)\sinh\gamma}{2\gamma},\qquad \gamma\coth\gamma=\frac{J_0+J_1}{2},\quad \gamma>0.$$

The first condition makes the last equation uniquely solvable. Then $\cos\theta=c$, and $g_0$ gives $q$ with $k=\gamma/J_0$. For identical profiles the test reduces to $J_0>1$ and $c=0$. No pair of these diagonal measurements distinguishes $\theta$ from $-\theta$; for $c=\pm1$ these are already the same phase modulo $2\pi$.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the monodromy transports the real Cauchy data $(u,u')$ over length $L$ for $u''=(q-E)u$. A twist imposes its unit scalar multiplier on both components; multipliers at the fixed energy need not have unit modulus. The dimensionless quantity $\gamma$ used here is the logarithm of the larger multiplier.
- [Diagonal value of a two-solution Green kernel](../sturm-liouville-dirichlet-problem/two-solution-green-kernels-on-the-line/kernel-self.md): by a Green diagonal we mean the value at $x=y$ of the continuous representative, not the integral of that value over the cell. In a two-solution kernel the two branches meet there. The twisted kernel will be a sum of translated two-solution kernels and in general is not real away from the diagonal.

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../operator-theory/spectral-theory/closed-nonnegative-form-representation.md): the twisted form is $\int_0^L(|u'|^2+q|u|^2)dx$ on $H^1$ functions satisfying the value twist. Adding a sufficiently large constant makes its form norm equivalent to $H^1$; the trace condition gives a closed subspace and interior test functions give density in $L^2$. The represented operator, after removing the constant, has the indicated expression and $H^2$ domain with both twists: interior tests give $u''\in L^2$, then integration by parts with arbitrary twisted boundary value forces the derivative twist, and the converse follows by the same integration. In particular $\lambda_0(q)$ is the infimum of the form quotient on nonzero periodic $H^1$ functions. This also gives the same infimum on a shifted cell by periodic extension and integration over a period.
- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): write $M(\lambda)$ for the monodromy for energy $\lambda$. Its determinant is one because the Wronskian of two solutions is constant, as follows by differentiation. The trace is continuous in $\lambda$: iterating the integral equation of the first-order Cauchy system on the finite cell gives a series of continuous terms bounded on compact parameter sets by $(CL)^n/n!$ for a uniform matrix bound $C$. For $\lambda<\min q$, the solution from $(1,0)$ has value greater than one at $L$ and the solution from $(0,1)$ has derivative greater than one at $L$. Indeed, while a shot is positive its second derivative is strictly positive, so these shots increase and cannot lose positivity after the start. Thus $\operatorname{tr}M(\lambda)>2$ there. A trace equal to two at a real energy would give an eigenvector with multiplier one and a periodic solution, whose Rayleigh quotient is that energy. Continuity therefore gives $\operatorname{tr}M(E)>2$ below the periodic bottom. This proves that the two multipliers are real, positive and distinct with product one.
- [Shift invariance of the principal matrix solution of a periodic linear system](principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md): take real solutions $y_+,y_-$ from eigenvectors of the larger and smaller multiplier, respectively. Periodicity and uniqueness give $y_\pm(x+L)=e^{\pm\gamma}y_\pm(x)$ on all of $\mathbb R$. A zero would give zeros at both ends of a length-$L$ interval. The restriction could be extended periodically as an $H^1$ test with zero endpoint values, and integration by parts on that interval would give quotient $E$, contrary to the assumption. Thus both solutions may be chosen everywhere positive. Let $W=y_+'y_- - y_+y_-'$; it is constant and positive since $W/(y_+ y_-)=(\log(y_+/y_-))'$ integrates to $2\gamma$ per period. Put $a=y_+y_-/W$ and $h(x)=\int_0^x(2a)^{-1}$. Then $a$ is positive periodic, $h$ differs from $\tfrac12\log(y_+/y_-)$ by a constant, and $h(x+L)=h(x)+\gamma$.
- [Derivative jump of the Green kernel at the diagonal](../sturm-liouville-dirichlet-problem/two-solution-green-kernels-on-the-line/deriv-within-kernel-jump.md): use the left-decaying $y_+$ and right-decaying $y_-$ to write the line kernel at $E$ as

$$G(x,y)=\frac{y_+(\min(x,y))y_-(\max(x,y))}{W}=\sqrt{a(x)a(y)}\,e^{-|h(x)-h(y)|}.$$

In $x$ it is continuous, solves the homogeneous equation off $y$ and has right derivative minus left derivative $-1$ at $y$. This is the sign for $-d^2/dx^2$. Since $h(x)-\gamma x/L$ is periodic, the kernel and each one-sided first derivative are bounded by a constant times $e^{-\gamma|x-y|/L}$ (the logarithmic derivatives of the solutions are bounded and periodic). In particular the line kernel defines a bounded $L^2$ operator by convolution domination. The jump gives $(H-E)Gf=f$ in distributions for compactly supported smooth $f$, with $Gf\in H^2(\mathbb R)$ since $q$ is bounded. This extends by density; neither nonzero Floquet solution nor a nontrivial combination decays at both ends, so there is no $L^2$ homogeneous solution.

For the cell sum $\sum_j e^{ij\alpha}G(x,y+jL)$, exponential decay gives absolute uniform convergence on the cell and permits differentiation off the source, with one-sided derivatives at the source. Shifting $x$ by $L$ multiplies the sum by $e^{i\alpha}$ by reindexing, also for its first derivative away from sources. In the cell interior its only derivative jump is $-1$ at $x=y$. Thus integration against a smooth interior forcing gives a solution with both boundary twists. The bounded kernel and the differential equation extend this inverse to $L^2(0,L)$: convergence of outputs and of their second derivatives in $L^2$ gives convergence in $H^2$ on the interval, preserving the boundary conditions. Uniqueness holds since neither monodromy eigenvalue lies on the unit circle. The formula in the statement follows from periodicity of $a$ and the increment of $h$.

On the diagonal the geometric series reduces to

$$g_\alpha(x)=a(x)\sum_{j\in\mathbb Z}e^{ij\alpha-|j|\gamma}=a(x)\frac{\sinh\gamma}{\cosh\gamma-\cos\alpha}.$$

This proves diagonal positivity even for complex boundary multipliers. Moreover $\int(2a)^{-1}dx=\gamma$ over a cell, so $J=\gamma(\cosh\gamma-\cos\theta)/\sinh\gamma$. The multiplier of $a$ in $g_\theta$ is $k=\gamma/J$, which is not generally one.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/intermediate-value-theorem.md): for $c=\cos\theta$ the function $\gamma(\cosh\gamma-c)/\sinh\gamma$ is the convex combination of $\gamma\tanh(\gamma/2)$ and $\gamma\coth(\gamma/2)$ with weights $(1+c)/2$ and $(1-c)/2$. Both functions are strictly increasing on $(0,\infty)$: the derivative of the first is positive, and that of the second has the sign of $\sinh\gamma-\gamma>0$. Their limits at zero are zero and two; both tend to infinity at infinity. Hence the image is exactly $(1-c,\infty)$ and there is precisely one inverse value when admissible.

For sufficiency start with such a profile. Take $a=g/k$ and the stated $h$; by construction its increment is $kJ=\gamma$. The two positive functions $v_\pm=\sqrt a\,e^{\pm h}$ have Wronskian $v_+'v_--v_+v_-'=2ah'=1$. In their second derivatives the mixed terms cancel since $2(\sqrt a)'h'+\sqrt a\,h''=0$. Therefore $v_\pm''/v_\pm=(\sqrt a)''/\sqrt a+(h')^2=q-E$ with the potential in the statement. This same calculation applied to the genuine Floquet solutions (constant multiples of $v_\pm$) proves necessity of that potential formula.

The reconstructed $E$ really is strictly below the periodic bottom. Put $b=v_+'/v_+$, real periodic with $b'+b^2=q-E$. For periodic $f\in H^1$ integration by parts gives $\int(|f'|^2+(q-E)|f|^2)=\int|f'-bf|^2$; the boundary term cancels. On the finite cell write $u=f/v_+$. Then $u(L)=e^{-\gamma}u(0)$, so $(1-e^{-\gamma})|u(0)|\le\sqrt L\|u'\|_2$ and $\sup|u|\le|u(0)|+\sqrt L\|u'\|_2$. As $v_+$ is bounded above and away from zero there and $u'=(f'-bf)/v_+$, one gets $\|f\|_2\le C\|f'-bf\|_2$ with some finite $C$. Thus $\lambda_0(q)-E\ge C^{-2}>0$. The constructed kernel and its diagonal now verify that the data are attained.

For a single profile with $\theta$ unknown, every allowed $c$ works by that construction. For fixed $\gamma$ the right side of the equation for $J$ strictly decreases as $c$ increases. Since it increases strictly in $\gamma$, the recovered $\gamma$ and hence $k$ strictly increase with admissible $c$. The positive term $k^2/(4g^2)$ therefore distinguishes the potentials; $c$ and not the sign of $\theta$ is all that the diagonal sees.

For the two labeled profiles the sum formula gives proportionality. Replacing $c$ by $-c$ and taking the half-sum and difference of the equations for $J_i$ yields exactly the stated scalar tests. The function $\gamma\coth\gamma$ increases from one to infinity, since its derivative has the sign of $\sinh\gamma\cosh\gamma-\gamma>0$. Conversely solve for $\gamma>0$, then compute $c$. If $|c|\le1$, the half-sum and difference identities imply the single-profile equation for $J_0$, so the constructed $q$ realizes $g_0$. The resulting second diagonal has ratio $(\cosh\gamma-c)/(\cosh\gamma+c)=J_0/J_1$ to the first. This is exactly $g_1/g_0$ by the assumed proportionality and the definitions of $J_i$. This proves full two-record sufficiency and uniqueness, with no choice of point-dependent phase.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=236), §9.2, Lemma 9.7, (9.27)–(9.28), printed p. 224, for the two-solution resolvent representation using the endpoint-adapted solutions and their Wronskian. The subground positivity, twist-weighted periodization and scalar normalization, the diagonal range and inverse formulas, and the unknown-phase classification are deductions here.
