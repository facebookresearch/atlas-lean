# Two inverse spectral sums locate a point mass on a Dirichlet string

A string on $(0,L)$, $L>0$ known, has unit tension, unit background mass per unit length, fixed ends, and one additional mass $m>0$ at $a\in(0,L)$. Let $\lambda_n$ be its squared angular frequencies, counted with multiplicity. Equivalently, with $d\mu=dx+m\delta_a$ they are the eigenvalues of

$$
 \int_0^L\overline{v'}u'\,dx=\lambda\int_{[0,L]}\bar v u\,d\mu\qquad (v\in H^1_0(0,L)),\qquad 0\ne u\in H^1_0(0,L).
$$

Both inverse sums converge. Subtract their values for the unloaded string and write

$$
 S=\sum_n\lambda_n^{-1}-L^2/6,\qquad D=\sum_n\lambda_n^{-2}-L^4/90,\qquad h=\frac{a(L-a)}{L}.
$$

Then $S=mh$ and $D=S^2+(2L/3)Sh$. Conversely a pair $(S,D)$ occurs for this model **if and only if**

$$
 S>0,\qquad 0<D-S^2\le L^2 S/6.
$$

The recovered mass and position are

$$
 h=\frac{3(D-S^2)}{2LS},\qquad m=S/h,\qquad a=\frac{L\pm\sqrt{L^2-4Lh}}2.
$$

The two positions are reflections of each other. They coincide precisely at the upper boundary $D-S^2=L^2S/6$. No further ambiguity is possible among single positive interior loads.

## Depends on

- [Trace characterization of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md): use $E=H^1_0(0,L)$ with inner product $\langle v,u\rangle_E=\int\overline{v^\prime}u^\prime$, linear in the second entry. The endpoint values vanish. The derivative identifies $E$ isometrically with the closed subspace of mean-zero functions of $L^2(0,L)$, with inverse integration from zero, so this energy norm is complete.
- [Sine-series representation of a fixed-end string displacement](../../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/fixed-end-string-sine-series.md): without the load the Dirichlet frequencies are $n\pi/L$ for $n\ge1$. The reciprocals in the sums here are those of their **squares** and fourth powers, respectively. We compute the unloaded constants by integration below, not by assuming a trace formula for a singular weight.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): each energy function has a continuous absolutely continuous representative, with $|u(x)-u(y)|\le\sqrt{|x-y|}\|u\|_E$. Thus the point term in the weak equation is defined. In the interiors of the two subintervals the weak equation gives $u^{\prime\prime}=-\lambda u$ distributionally; integrating the continuous right side twice shows that $u$ is classical there, with finite one-sided derivatives at $a$. Integration by parts on both subintervals then gives $u^\prime(a-)-u^\prime(a+)=\lambda m u(a)$. Conversely the two ODEs, continuity, zero ends and this jump give the weak equation, including when $u(a)=0$.
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): let $g_y(x)=G(x,y)=\min(x,y)(L-\max(x,y))/L$. Integrating its two constant slopes against $u^\prime$ gives $\langle g_y,u\rangle_E=u(y)$; in particular $\|g_y\|_E^2=G(y,y)$. Set $B_yu=g_y u(y)$. Then the positive self-adjoint operator $T=\int_0^L B_y\,dy+m B_a$ represents the mass form in $E$: $\langle v,Tu\rangle_E=\int\bar v u\,d\mu$. In fact $\|g_y-g_x\|_E\le\sqrt{|x-y|}$ by the evaluation estimate, and $\|g_y\|_E\le\sqrt{L}/2$, so $y\mapsto B_y$ is operator-norm continuous by adding and subtracting the mixed rank-one term. This justifies the integral by norm-convergent Riemann sums.
- [Compact operators as a closed star ideal](../../../operator-theory/compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md): all the Riemann sums have finite rank, hence are compact, and compact operators are norm closed. Thus $T$ is compact. It is injective since $\langle u,Tu\rangle_E\ge\int|u|^2dx$ vanishes only for $u=0$.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): take an energy-orthonormal eigenbasis $(v_n)$ of $T$, with positive eigenvalues $t_n$ since it is positive and injective. The weak string equation is precisely $u=\lambda Tu$, hence the numbers $t_n$ are the reciprocals of all the string eigenvalues with their multiplicities. Parseval in this basis gives $\sum_n |v_n(x)|^2=\|g_x\|_E^2=G(x,x)$. Likewise $\sum_n t_n|v_n(x)|^2=\langle g_x,Tg_x\rangle_E=\int G(y,x)^2d\mu(y)$.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): each $t_n=\int |v_n(x)|^2d\mu(x)$ because $\|v_n\|_E=1$. Summing these identities, and also summing them after multiplication by $t_n$, uses only nonnegative integrands. Tonelli and the two Parseval identities yield $\sum_n t_n=\int G(x,x)d\mu(x)$ and $\sum_n t_n^2=\iint G(x,y)^2d\mu(x)d\mu(y)$. Both are finite since $G$ is bounded and $\mu$ finite. In particular the argument justifies evaluating the diagonal even for the added atom.
- [Trace-class operators on an arbitrary Hilbert space](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md): as $T$ is positive, the finite first sum proves trace class; the second is the trace of $T^2$ in the same eigenbasis. For length measure alone the first integral is $\int_0^L x(L-x)/L\,dx=L^2/6$. For any $y\in[0,L]$, split the squared kernel at $y$ to get

$$
 \int_0^L G(x,y)^2dx=\frac{(L-y)^2y^3+y^2(L-y)^3}{3L^2}=\frac L3G(y,y)^2.
$$

Integration in $y$ gives the free second sum $L^4/90$, using $\int_0^1 t^2(1-t)^2dt=1/30$. Adding $m\delta_a$ in the first trace adds $mG(a,a)=mh$. In the second trace the two mixed terms add $2mLh^2/3$ and the atom paired with itself contributes $m^2h^2$. This proves the claimed excesses.

For $0<a<L$ we have $0<h\le L/4$, with equality only at $a=L/2$. The two trace identities now force exactly the displayed inequalities and inverse formulas. Conversely, from any data satisfying the inequalities those formulas give $0<h\le L/4$, $m>0$ and real roots strictly between zero and $L$. Substitution in the identities gives the original data. Reflection $u(x)\mapsto u(L-x)$ preserves both forms when the mass is moved from $a$ to $L-a$, so even the full spectrum cannot distinguish the two roots.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=141), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Example 4.2.1, (4.2.1)–(4.2.4), printed pp. 131–132, for the unloaded Dirichlet interval modes; §6.1.2, (6.1.15)–(6.1.16), printed p. 211, for the fixed-end Dirichlet setup. The loaded-string formulation, trace identities, recovery up to reflection and characterization of admissible pairs are deductions here.
