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

For true data take $s=p$ to certify the error solely from $r$ and the measurements. In particular the unweighted $L^1$ error in $1/r$ is at most $\mathcal E(r)/\min Z$. **Stability.** Take a second dataset, marked with tildes, from another such operator on the same interval at the same two energies. If $m\le p,\tilde p\le M$ and $\|\tilde p'\|_\infty\le H$, put

$$\eta=M\|(X-\tilde X)'\|_1+H\|X-\tilde X\|_1+m^{-1}\|Z-\tilde Z\|_1+\|F-\tilde F\|_1+\sum_{e=a,b}\big(M|X(e)-\tilde X(e)|+|B_e-\tilde B_e|\big).$$

Then $\|p-\tilde p\|_1\le M^2\eta/\min Z$. This gives no $L^1$ estimate for $q$.

**Range test.** For an integer $m\ge2$, call a trial admissible if it is a polynomial with rational coefficients in $(x-a)/(b-a)$ satisfying $1/m\le r\le m$ on $[a,b]$. Smooth data $0<d_1<d_2$ as above come from such an operator if and only if, for some $m$, the infimum of $\mathcal E$ over admissible trials is zero and, for a sequence of admissible trials $r_j$ with $\mathcal E(r_j)\to0$, the $L^1$ limit $v$ of $1/r_j$ is such that $1/v$ has a smooth representative on $[a,b]$. That limit does not depend on the sequence or on $m$, and the smooth representative of $1/v$ is $p$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md): $H$ is that operator with weight $r=1$. Its boundary angles $\theta_a,\theta_b$ are not multiples of $\pi$ (Dirichlet conditions are excluded), and the Robin constants here are $\alpha=\cot\theta_a$ and $\beta=-\cot\theta_b$. The shifted form on $H^1$ is $Q_E(f)=\int[p|f'|^2+(q-E)|f|^2]+\alpha|f(a)|^2+\beta|f(b)|^2$.
- [Green kernel of the regular Sturm–Liouville resolvent](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/green-kernel-resolvent.md) gives the resolvent kernel $G_E(x,y)$ whose diagonal is measured.
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md) gives the lowest eigenvalue $\lambda_1(H)$ (the first term of the increasing eigenvalue sequence there).

## Proof depends on

- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/lowest-eigenvalue-minimum.md): below $\lambda_1$ the shifted form is positive, so the left and right Robin solutions have no zeros and can be taken positive.
- [Green kernel of the regular Sturm–Liouville resolvent](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/green-kernel-resolvent.md): writes the diagonal at one energy as a product of the two endpoint solutions over their Wronskian, which gives the single-energy formulas for $q,\alpha,\beta$, their converse and the one-energy ambiguity.
- [Ordered first resolvent identity](../../../operator-algebras/banach-algebras-and-functional-calculus/riesz-integral/resolvent-mul-resolvent.md): gives $d_1<d_2$ and, by comparing the two single-energy formulas, the flux equation with its boundary conditions; the residual certificate and the stability estimate follow from it.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): rational polynomial trials approximate $p$ in $C^1$, which gives the converse direction of the range test.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the weighted expression, Lagrange identity and modified Wronskian; §9.2, Lemma 9.7, (9.27)–(9.28), printed pp. 224–225, for the forward endpoint-solution kernel; §2.4, (2.84), printed p. 85, for the first resolvent identity. The two-energy flux equation, identification and range test, residual certificate, perturbation estimate and one-energy ambiguity are deductions here.
