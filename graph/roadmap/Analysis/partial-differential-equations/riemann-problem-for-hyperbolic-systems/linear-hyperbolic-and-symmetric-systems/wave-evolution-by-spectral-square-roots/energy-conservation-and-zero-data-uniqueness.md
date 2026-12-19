# Energy conservation and zero-data uniqueness for abstract waves

Let $A$ be a nonpositive self-adjoint operator on a complex Hilbert space $H$, and $B=(-A)^{1/2}$. Take an open time interval $I$, a time $s\in I$, and a continuous force $f:I\to H$. Suppose $u\in C^1(I;H)$ solves $u''=Au+f$ in the following tested sense: for every $h\in D(A)$ the scalar function $\langle h,u(t)\rangle$ is twice differentiable and

$$
 \frac{d^2}{dt^2}\langle h,u(t)\rangle=\langle Ah,u(t)\rangle+\langle h,f(t)\rangle.
$$

If $u(s)\in D(B)$, then $u(t)\in D(B)$ throughout $I$, $Bu:I\to H$ is continuous, and the exact work balance is

$$
 E(t)=E(s)+\int_s^t\operatorname{Re}\langle u'(r),f(r)\rangle\,dr,\qquad E(t)=\tfrac12\big(\|u'(t)\|^2+\|Bu(t)\|^2\big).
$$

In particular, for $u''=Au$ the energy is constant and a solution with zero initial displacement and velocity vanishes identically. Two solutions of the tested equation with the same force and the same initial displacement and velocity coincide. No spectral gap or injectivity of $B$ is needed; nor is a time derivative of $Bu$ assumed to exist.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): inner products are linear in the second variable. For $u(t)\in D(A)$ with a strong second derivative satisfying the wave equation, moving $A$ onto the fixed test vector gives the tested equation. Its right side is continuous in time for fixed $h$, so ordinary scalar integration is valid.
- [Sine propagator for an abstract wave equation](abstract-wave-sine-propagator.md): with the sign convention $B=\sqrt{-A}$ the restoring term is $-B^2u$. Consequently the potential term in the energy is positive. The square root does not require an inverse of $B$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral resolution of $B$ exists on arbitrary $H$. The domain $D(B)$ is the finite-energy displacement domain; no hypothesis that $u(t)$ is twice differentiable as an $H$-valued function occurs in the statement.

## Proof depends on

- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/projection-valued-measures.md): write $P_N=\mathbf1_{[0,N]}(B)$, the spectral projection cutting off frequencies above $N$. Its range is contained in $D(B^2)=D(A)$, and $B P_N$ and $B^2 P_N$ are bounded self-adjoint operators, with norms at most $N$ and $N^2$. The projections are increasing and converge strongly to the identity by countable additivity, since the union of the frequency intervals contains the spectrum of $B$.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): to justify differentiation at cutoff, put $w=P_Nu$ and $F_N=-B^2P_Nu+P_N f$. For every $x\in H$ use the allowed test $h=P_Nx$: $(\langle x,w\rangle)^{\prime\prime}=\langle x,F_N\rangle$. Integrating once, $\langle x,w^\prime(t)-w^\prime(s)\rangle=\int_s^t\langle x,F_N(r)\rangle dr$. Since $F_N$ is norm continuous, its vector integral exists and pairing it with $x$ gives that scalar integral (pass from Riemann sums by continuity). As this holds for every $x$, $w^\prime(t)=w^\prime(s)+\int_s^tF_N(r)dr$. The fundamental theorem of calculus thus gives a strong second derivative $w^{\prime\prime}=-B^2w+P_Nf$.
- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): $w$ and $w^\prime$ lie in the cutoff range. There the square root is bounded, so $Bw$ has strong derivative $Bw^\prime$. Differentiating $E_N=(\|w^\prime\|^2+\|Bw\|^2)/2$ gives $E_N^\prime=\operatorname{Re}\langle w^\prime,-B^2w+P_N f\rangle+\operatorname{Re}\langle Bw^\prime,Bw\rangle=\operatorname{Re}\langle P_Nu^\prime,P_N f\rangle$. This cancellation is made before removing the cutoff, not by applying the unbounded $B$ to $u^\prime$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): integrate the last identity from $s$ to $t$, using the negative of the reversed integral if $t<s$. Strong convergence of the projections gives pointwise convergence of the power input. Its magnitude is bounded by $\|u^\prime(r)\|\|f(r)\|$, integrable on the compact interval between $s$ and $t$. At $s$, $BP_Nu(s)=P_NBu(s)\to Bu(s)$ and $P_Nu^\prime(s)\to u^\prime(s)$. Hence $E_N(t)$ has the finite limit on the right of the claimed work balance for every $t$.
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): the squared cutoff displacement norm is $\|BP_Nu(t)\|^2=\int_{[0,N]}r^2\,d\mu_{u(t)}(r)$, where $\mu_x$ is the scalar spectral measure of $B$ at $x$. Monotone convergence gives the full squared spectral integral. It is finite by the preceding energy limit, since $P_Nu^\prime(t)\to u^\prime(t)$. This proves $u(t)\in D(B)$ and identifies $\lim_N E_N(t)=E(t)$ exactly. Moreover $E$ is continuous by the work formula, and $E_N$ increases to $E$. On any compact time interval the convergence is uniform: the increasing open sets where $E-E_N<\epsilon$ cover it, so one of them covers it. Since $\|(I-P_N)Bu(t)\|^2\le 2(E(t)-E_N(t))$, the continuous functions $BP_Nu$ converge to $Bu$ uniformly on that interval. This proves the asserted continuity.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the estimate $|\langle P_Nu^\prime,P_Nf\rangle|\le\|u^\prime\|\|f\|$ used above is Cauchy–Schwarz and contractivity. When the force is zero the power input vanishes, hence $E(t)=E(s)$. Zero data imply $\|u^\prime(t)\|=0$ for all $t$, so $u(t)=u(s)=0$. It would be incorrect to infer $u=0$ merely from $Bu=0$ if the kernel is nontrivial: a constant displacement in $\ker B$ can have energy zero. For equal forces and equal data, subtract the two tested equations. The difference has zero initial displacement in $D(B)$, so zero-data uniqueness applies, even if neither initial displacement separately was assumed to have finite energy.

## Related topics

- [Duhamel formula for a forced wave equation in Hilbert space](duhamel-formula-for-the-forced-abstract-wave-equation.md): constructs a zero-data solution for graph-continuous forcing. Any other solution with the same data and force in the tested class must agree with it.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1: deriving the cosine–sine solution for classical data is posed as an exercise in Problem 5.3, (5.8)–(5.10), printed pp. 148–149; proving energy preservation via a unitary realization under an injective factorization is posed as an exercise in Problem 5.4, printed pp. 149–150. Reduction when the factor has a kernel is posed as an exercise in Problem 5.5, printed p. 150. Here the operator called $H$ in (5.8) is $-A$. Theorem 3.2, (3.29)–(3.30), printed p. 104, supplies the spectral domain and norm formula. The cutoff proof of the work balance for tested solutions, propagation of finite energy and zero-data uniqueness are deductions here.
