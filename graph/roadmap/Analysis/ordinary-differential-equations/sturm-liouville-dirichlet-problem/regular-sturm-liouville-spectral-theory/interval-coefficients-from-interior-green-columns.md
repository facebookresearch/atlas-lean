# Interval coefficients from interior Green columns

Consider $Hf=-(pf')'+qf$ on a known finite interval $[L,R]$, in $L^2(dx)$ with ordinary Lebesgue measure. Both coefficients are real and smooth, $p>0$, and the finite Robin conditions are $pf'(L)=\alpha f(L)$ and $pf'(R)=-\beta f(R)$ with unknown real $\alpha,\beta$. Fix a known energy $E$ strictly below the first eigenvalue. Write $G(x,y)$ for the continuous kernel of $(H-E)^{-1}$. The source positions, spatial coordinate and normalization of the Green function are known. Smoothness on a closed interval means smooth extendibility across its endpoints; at a column's own source we distinguish its two smooth one-sided branches.

**Experiment 1: finitely many columns.** At distinct interior points $a=y_1<\cdots<y_m=b$, $m\ge2$, record $C_j(x)=G(x,y_j)$ for every $x$. The unknown coefficients are determined throughout $[a,b]$, but on each exterior interval the leading coefficient is free, subject only to positivity, smoothness and matching the recovered coefficient at the hull. Here is an exact data test, including intermediate columns and the exterior pieces:

1. Require real, strictly positive, continuous columns, smooth on either side of their own source. Put $U=C_m$ restricted to $[L,b]$, $V=C_1$ restricted to $[a,R]$. Require $U(a)=V(b)=h>0$.
2. Require $J=U'V-UV'>0$ on $[a,b]$, using the displayed branches at the ends. There recover

$$p=h/J,\qquad q=E+(pU')'/U=E+(pV')'/V.$$

3. For **every** measured source $y_j$ and all $x\in[L,R]$ require

$$C_j(x)=U(\min(x,y_j))V(\max(x,y_j))/h.$$

These tests are sufficient. All partners are obtained by extending the recovered $p$ to any smooth positive function on $[L,R]$, then setting $q=E+(pU')'/U$ on $[L,b]$ and $q=E+(pV')'/V$ on $[a,R]$. The Robin coefficients are necessarily $\alpha=p(L)U'(L)/U(L)$ and $\beta=-p(R)V'(R)/V(R)$. In particular, for realizable records the columns at the two extremes already predict all the interior columns. For a single absolute column the replacement for steps 1–3 is given below.

**Experiment 2: the diagonal and a normalized column.** Given a known interior $s$, measure $d(x)=G(x,x)$ and $w(x)=G(x,s)/G(s,s)$. This time both coefficients and both Robin conditions are determined on the **whole** interval. The exact range consists of smooth $d>0$ and positive continuous $w$, smooth on each side of $s$, with $w(s)=1$, for which

$$k(x)=\operatorname{sgn}(s-x)\left(2\frac{w'(x)}{w(x)}-\frac{d'(x)}{d(x)}\right),\quad x\ne s,$$

extends to one smooth, strictly positive function on $[L,R]$. Put $v=\sqrt d$. Then

$$p=1/(dk),\qquad q=E+(pv')'/v+1/(4pd^2),$$

$$\alpha=p(L)v'(L)/v(L)+1/(2d(L)),\qquad \beta=-p(R)v'(R)/v(R)+1/(2d(R)).$$

Neither the diagonal alone nor even one *absolute* rather than normalized column alone gives this global identification.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the two endpoint traces are taken in flux coordinates. The sign on the right in the definition of $\beta$ is part of the convention. There is no first-derivative drift or unknown integration weight here; an unknown weight would change the experiment.

## Proof depends on

- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md): with these conventions the shifted form is $Q_E(f)=\int[p|f'|^2+(q-E)|f|^2]+\alpha|f(L)|^2+\beta|f(R)|^2$. Its natural completion is $H^1(L,R)$; both traces are continuous there by the one-dimensional fundamental theorem of calculus and Cauchy–Schwarz. At a source $y$ a Green column $C$ solves the homogeneous equation on either side, is continuous and has $p(y)(C'(y-)-C'(y+))=1$. Integration by parts then gives $Q_E(C,f)=f(y)$ for real test functions, including continuous piecewise smooth tests and their $H^1$ limits.
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md): forward columns are strictly positive, even at the finite Robin ends. Indeed $Q_E(f)\ge(\lambda_1-E)\|f\|_2^2$ by the minimum principle. This extends from the operator domain to $H^1$: smooth approximants can have their endpoint derivatives corrected by multiples of $x-L$ or $x-R$ times cutoffs equal to one at the respective endpoint, of support tending to zero; for each smooth approximant these corrections have vanishing $H^1$ norm and preserve endpoint values. Test the real column equation with $C^- =\max(-C,0)$. Its left side is $-Q_E(C^-)$ and its right side $C^-(y)\ge0$, hence $C^-=0$. At a zero away from $y$, nonnegativity forces derivative zero in the interior, or the finite Robin condition does so at an endpoint. Uniqueness for the linear system in $(C,pC')$ would make that entire branch zero up to $y$. At $y$ a zero is impossible: the slopes at a nonnegative minimum satisfy $C'(y-)\le0\le C'(y+)$, opposite to a positive unit flux drop.

Conversely, suppose the constructed coefficients and conditions have a strictly positive piecewise smooth solution $C$ with this unit drop at $y$. Writing $f=Cv$ and integrating the mixed term by parts on the two pieces gives

$$Q_E(f)=\int_L^R p C^2|(f/C)'|^2\,dx+|f(y)|^2/C(y).$$

The outer boundary terms cancel with the Robin terms, and the interior term is the flux drop divided by $C(y)$. The right side is positive for nonzero $f$: equality makes $f/C$ constant on both pieces with equal values at $y$, and $f(y)=0$. Since the Rayleigh minimum is attained for this regular problem, $E$ is strictly below its lowest eigenvalue. Thus the drop condition is not just a formal resolvent normalization at an energy of unknown spectral position.
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md): write the forward kernel as $G(x,y)=A(\min(x,y))B(\max(x,y))/W$, with $A,B$ the respective endpoint solutions and $W=p(A'B-AB')$. Each extreme column has its own constant multiplier on its inward branch: $U=A B(b)/W$, $V=A(a) B/W$, while $h=A(a)B(b)/W$. In particular $p(U'V-UV')=h$. Substitution gives the product test for every measured $y_j$, including $x$ **outside** the hull. The flux drop can also be read directly from this forward representation.

For the converse, a smooth positive extension of $p=h/J$ always exists. By one-sided extendibility and positivity, extend across $a,b$ for a short distance, then splice its logarithm to constants by smooth cutoffs. On the hull $(pJ)'=0$ gives $(pU')'V-U(pV')'=0$, so the formulas for $q$ agree. Since $U$ is smooth through $a$ and $V$ through $b$, they define a globally smooth $q$. Every product in step 3 solves the homogeneous equation on either side, has the required endpoint fluxes, and has left minus right flux $pJ/h=1$ at its source. The positivity certificate above shows the energy is subground. Uniqueness of the Green columns then follows from invertibility (the difference of two candidate columns is a global homogeneous solution satisfying the boundary conditions). Conversely the forward calculation forces just these restrictions and formulas. A positive bump perturbation of $p$ supported off the hull, followed by the forced change of $q$, leaves all columns unchanged. The description concerns freedom of $p$; it does not say $q$ can be changed independently of it.

For **one absolute column** $C$ at $s$, the exact range consists of positive continuous functions smooth on both sides with $C'(s-)>C'(s+)$. To see sufficiency, extend the left and right branches smoothly and positively near $s$ to functions $U_0,V_0$, respectively. Set $J_0=U_0'V_0-U_0V_0'$. At $s$ this is $C(s)(C'(s-)-C'(s+))>0$. Choose $p=C(s)/J_0$ near $s$ and extend smoothly and positively to the whole interval. On each side put $q=E+(pC')'/C$; the two expressions have the same smooth extension at $s$ because $(pJ_0)'=0$ there. Use the endpoint flux ratios of $C$. Now the unit drop and the preceding form identity verify the construction. More generally all single-column partners are obtained by taking any smooth positive $p$ with $p(s)=1/[C'(s-)-C'(s+)]$ for which the two expressions for $q$ match smoothly at $s$, using those expressions and flux ratios. Necessity follows from the homogeneous equations and the jump. Infinitely many such partners arise already by perturbing the constructed $p$ by arbitrarily small bumps away from $s$.
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md): for the diagonal experiment choose the two endpoint solutions with positive signs. They have no zeros anywhere: positivity of the columns gives positivity of the relevant branches up to arbitrary interior sources, and a putative zero at the opposite endpoint would give a solution satisfying its own Robin condition and vanishing there. In that case use that solution in the shifted form: integration by parts would give zero since the new boundary value is zero, contrary to $E<\lambda_1$. Thus $d=AB/W>0$ everywhere and $W>0$. Differentiating gives

$$ (\log(A/B))'=W/(pAB)=1/(pd),\qquad (\log(AB))'=d'/d.$$

The normalized column is $A(x)/A(s)$ on the left, $B(x)/B(s)$ on the right. Hence its signed logarithmic derivative gives exactly $k=1/(pd)$ in the range test. For arbitrary data passing the test let $h(x)=\tfrac12\int_s^x k(t)dt$ and set $A=v e^h$, $B=v e^{-h}$. These functions have $AB=d$ and $p(A'B-AB')=1$. Also $(pA')'/A=(pv')'/v+p(h')^2$ since $(ph'v^2)'=0$; the same holds for $B$. This is precisely $q-E$ above. Their flux ratios give the claimed endpoint parameters. The product kernel has diagonal $d$, and its two normalized branches agree with $w$, since their logarithmic derivatives agree separately and the three values at $s$ equal one after normalization. Its column at $s$ is positive with unit jump, so the positivity certificate proves that it really is a subground resolvent kernel. In particular the full kernel is $\sqrt{d(x)d(y)}\exp(-|h(x)-h(y)|)$.

For explicit diagonal ambiguity fix $d\equiv1$: for every smooth $p>0$ take $q=E+1/(4p)$ and $\alpha=\beta=1/2$. The product construction realizes exactly that diagonal in every case. The one-column perturbations above retain even the absolute column, and therefore also its normalization. The two types of data remove different ambiguities.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the weighted differential expression, Lagrange identity and modified Wronskian; §9.2, Lemma 9.7, (9.27)–(9.28), printed pp. 224–225, for the forward resolvent kernel from endpoint solutions. The column range test, source-hull reconstruction and exterior ambiguity, and the diagonal-plus-normalized-column inverse and range are deductions here.
