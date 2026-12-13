# Recovering a rod from two resolvent diagonals

On a known compact interval $[a,b]$ consider $Hu=-(pu')'+qu$ in $L^2(dx)$, with unknown smooth real coefficients $p>0,q$ and unknown finite real Robin constants $pu'(a)=\alpha u(a)$, $pu'(b)=-\beta u(b)$. Measure the entire diagonal $d_i(x)=G_{E_i}(x,x)$ of the resolvent kernel relative to ordinary $dx$, at **two known energies** $E_1<E_2<\lambda_1(H)$, where $\lambda_1$ is the lowest eigenvalue. The traces are in the same spatial coordinate and absolute normalization. There is no off-diagonal measurement.

These two functions uniquely determine $p,q,\alpha,\beta$. A single such function does not. The reconstruction below is valid even when the ratio $d_1/d_2$ has stationary points or stationary intervals. It uses a weighted $L^1$ certificate for the reciprocal leading coefficient and gives a range test for proposed data.

First require smooth $0<d_1<d_2$ on the **closed** interval. Put $v_i=\sqrt{d_i}$ and define from the data alone

$$w=v_1v_2,\qquad X=w(v_1'/v_1-v_2'/v_2),\qquad Z=\tfrac{w}{4}(d_1^{-2}-d_2^{-2}),\qquad F=(E_2-E_1)w.$$

Write $H_0(x)=w(x)(d_1(x)^{-1}-d_2(x)^{-1})/2$ and $B_a=-H_0(a)$, $B_b=H_0(b)$. Then $Z$ has a positive minimum. The unknown $p$ must solve the **flux equation**

$$(Xp)' + Z/p=F,\qquad X(a)p(a)=B_a,\quad X(b)p(b)=B_b.$$

In particular $X(a)<0<X(b)$ is necessary; $X$ necessarily vanishes somewhere. A positive smooth solution of this equation with both boundary conditions is sufficient. It gives, using either index $i$,

$$q=E_i+(pv_i')'/v_i+1/(4p d_i^2),\qquad \alpha=(pv_i'/v_i+1/(2d_i))(a),\qquad \beta=(-pv_i'/v_i+1/(2d_i))(b).$$

**Residual certificate.** For a positive $C^1$ trial $r$, set $R(r)=(Xr)'+Z/r-F$, $b_e(r)=(Xr)(e)-B_e$ at $e=a,b$, and $\mathcal E(r)=\|R(r)\|_1+|b_a(r)|+|b_b(r)|$. For any two such trials $r,s$,

$$\int_a^b Z\,|1/r-1/s|\,dx\ \le\ \|R(r)-R(s)\|_1+\sum_{e=a,b}|b_e(r)-b_e(s)|.$$

For true data take $s=p$ to certify the error solely from $r$ and the measurements. In particular the unweighted $L^1$ error in $1/r$ is at most $\mathcal E(r)/\min Z$. A data-only reconstruction by polynomial trials, and the stability estimate comparing different datasets, follow below.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md): the endpoint lines here use the actual leading coefficient in the flux. The sign on the right is part of our convention. For the smooth finite Robin problem, the shifted form on $H^1$ is $Q_E(f)=\int[p|f'|^2+(q-E)|f|^2]+\alpha|f(a)|^2+\beta|f(b)|^2$.

## Proof depends on

- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md): below the first eigenvalue $Q_E(f)\ge(\lambda_1-E)\|f\|_2^2$ on the form domain. The estimate extends from smooth operator-domain tests to $H^1$ by density: approximate first by smooth functions, then correct their endpoint derivatives with linear functions vanishing at the endpoints times cutoffs supported arbitrarily close to each respective end. For each smooth function these fixed derivative corrections have arbitrarily small $H^1$ norm. Endpoint values are continuous in $H^1$ on a bounded interval. A nontrivial real left Robin solution cannot have a first zero on $(a,b]$: truncate it to zero from that zero onwards. The resulting nonzero $H^1$ function has zero shifted form by integration by parts, a contradiction. Its value at $a$ cannot vanish either, by the finite Robin condition and uniqueness for the first-order system in $(u,pu')$. The reflected argument applies to the right Robin solution. Normalize both solutions to be positive.
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md): at a single subground energy write the left and right positive solutions as $A,B$. The kernel is $A(\min(x,y))B(\max(x,y))/W$ with $W=p(A'B-AB')\ne0$. It is positive: for an interior $y$ its real column $C$ has left minus right flux one at $y$ by this formula; integration by parts gives $Q_E(C)=C(y)>0$, forcing $W>0$. The product formula extends strictly positively to both endpoints. Its diagonal $d=AB/W$ satisfies $(\log(A/B))'=1/(pd)$. Conversely for **any** smooth $d,p>0$, put $v=\sqrt d$ and $h(x)=\int_a^x(2pd)^{-1}\,dt$ (the integrand is evaluated at $t$). The two functions $A=v e^h$, $B=v e^{-h}$ have $p(A'B-AB')=1$. Direct differentiation, using $(ph'v^2)'=0$, gives

$$ (pA')'/A=(pB')'/B=(pv')'/v+1/(4pd^2).$$

The endpoint flux ratios give exactly the formulas for $\alpha,\beta$ in the statement. The forward factorization, or the homogeneous equations and the unit jump, reproduces $d$; when starting with a genuine $d$, its endpoint solutions differ from these only by constants, since their logarithmic derivatives agree. To check the required *subground* property in the converse, use the left solution $A$ in the shifted form. Integration by parts in $f=A(f/A)$ gives

$$Q_E(f)=\int_a^b p A^2 |(f/A)'|^2\,dx+\frac{|f(b)|^2}{d(b)}.$$

Here the left terms cancel, and the right term is $p(A'/A-B'/B)(b)=1/d(b)$. This expression vanishes only for zero $f$; the attained Rayleigh minimum implies $E<\lambda_1$. Taking $d\equiv1$ illustrates one-energy nonuniqueness explicitly: every smooth $p>0$ gives that diagonal with $q=E+1/(4p)$ and $\alpha=\beta=1/2$.
- [Ordered first resolvent identity](../../../not-yet-classified/riesz-integral/resolvent-mul-resolvent.md): the resolvent identity with the $H-E$ convention yields $d_2(x)-d_1(x)=(E_2-E_1)\int_a^b G_{E_1}(x,y)G_{E_2}(y,x)\,dy>0$. Equality of these kernels as operators gives pointwise equality because the kernels and their product integrals are continuous; this includes $x=a,b$. Subtract now the two single-energy potential formulas and multiply by $w$: $(Xp)'=v_2(pv_1')'-v_1(pv_2')'$ and thus $(Xp)'=F-Z/p$. Equating the left and right Robin constants at the two energies gives $B_a,B_b$. Conversely the flux equation ensures equal potentials, the endpoint fluxes ensure equal Robin constants, and the single-energy converse proves both prescribed diagonals and the subground condition for this same operator.

For the certificate write $u=r-s$. Then $R(r)-R(s)=(Xu)'-Zu/(rs)$. Multiply by $\operatorname{sgn}u$ (zero at zero) and integrate. Almost everywhere $\operatorname{sgn}(u)(Xu)'=(X|u|)'$: the ordinary chain rule holds off the zero set and the derivative of an absolutely continuous function vanishes almost everywhere on a level set. In this $C^1$ case zeros with nonzero derivative are isolated, hence countable, and at every remaining zero $|u|$ has derivative zero. The exact signed boundary term is $[X|u|]_a^b$. Taking absolute values of its two contributions and of the residual integral gives the stated estimate. There is no sign assumption on $X$ and no division by it, including on flat zero intervals. With zero residual the positive weight gives uniqueness of $1/p$ almost everywhere and hence everywhere by continuity.

**Stability between actual datasets.** Use tildes for the second dataset, on the same interval and at the same two energies. Apply the first dataset's certificate with $r=\tilde p$. If $m\le p,\tilde p\le M$ and $\|\tilde p'\|_\infty\le H$, the measured discrepancy

$$\eta=M\|(X-\tilde X)'\|_1+H\|X-\tilde X\|_1+m^{-1}\|Z-\tilde Z\|_1+\|F-\tilde F\|_1+\sum_{e=a,b}\big(M|X(e)-\tilde X(e)|+|B_e-\tilde B_e|\big)$$

bounds $\mathcal E(\tilde p)$ by subtraction of the tilded equations and the product rule. Therefore $\|p-\tilde p\|_1\le M^2\eta/\min Z$. In particular this is an $L^1$ leading-coefficient estimate from $C^2$ diagonal errors on classes with uniform positive lower bounds for $d_1,d_2,Z$, bounded $C^2$ norms of the diagonals and the indicated bounds on the coefficients: all displayed data expressions and first derivatives of $X$ are smooth functions of those bounded jets with denominators bounded away from zero. This is not an $L^1$ stability theorem for the differentiated potential $q$.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the following countable range test does not presuppose a solution of the flux equation. For each integer $m\ge2$ enumerate rational-coefficient polynomials in the affine coordinate $(x-a)/(b-a)$ with $1/m\le r\le m$ throughout. Compute the infimum of $\mathcal E(r)$ over that list. Require some $m$ with infimum zero and, for such an $m$, choose for each $j\ge1$ the first trial $r_j$ with $\mathcal E(r_j)<1/j$. Compute the $L^1$ limit $v$ of the reciprocals. The final test is that $1/v$ have a smooth representative on the closed interval. This is an exact range criterion using full function data and limits, not a finite decision procedure.

Indeed the weighted certificate makes the reciprocals Cauchy in $L^1$, independently of near-minimizer choices, and $1/m\le v\le m$ almost everywhere. Taking reciprocals is Lipschitz on this compact positive interval, so $r_j\to r=1/v$ in $L^1$. If the smoothness test passes, use its unique continuous representative, still between these bounds. For any smooth $\phi$ on the closed interval, integration by parts gives

$$\int R(r_j)\phi=[Xr_j\phi]_a^b-\int Xr_j\phi'+\int(Z/r_j-F)\phi.$$

All integrals converge by the two $L^1$ limits; the two boundary residuals force the boundary terms to converge to $B_b\phi(b)-B_a\phi(a)$. First choose interior tests to obtain the flux equation for $r$ and then arbitrary endpoint values to recover both boundary conditions. The smooth representative is therefore a true solution. Conversely, for a true smooth $p$, choose $m$ with strict slack in both bounds. Real polynomials in the affine coordinate separate points and contain constants, hence uniformly approximate continuous functions by Stone–Weierstrass. Approximate the first derivative of $p$ in that coordinate uniformly by polynomials, integrate and approximate the integration constant and polynomial coefficients by rationals. This approximates $p$ in $C^1$ while preserving the two order bounds for sufficiently accurate trials. The residual tends to zero. The certificate forces their reciprocal limit, and that of any residual-minimizing sequence, to be $1/p$. If more than one $m$ has infimum zero, the same two-trial estimate applied across the lists identifies their limits. This proves reconstruction and both directions of the range test.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the weighted expression, Lagrange identity and modified Wronskian; §9.2, Lemma 9.7, (9.27)–(9.28), printed pp. 224–225, for the forward endpoint-solution kernel; §2.4, (2.84), printed p. 85, for the first resolvent identity. The two-energy flux equation, identification and range test, residual certificate, perturbation estimate and one-energy ambiguity are deductions here.
