# Shortest spectral arcs from finite unitary return data

Fix $n\ge1$ and a time step $T>0$. The exact complex data are $c_0=1,c_1,\ldots,c_n$, where $c_j=\langle v,e^{-ijTA}v\rangle$ for a unit vector $v$ and an unknown self-adjoint generator $A$; inner products are linear in the second variable. Neither a band center nor a dimension is prescribed. What is the **least ordinary width** of an interval containing the spectral law of the state in some realization? This does not bound the spectrum invisible to the state.

Use the unit-circle phase $z=e^{-iTE}$ for energy $E$, so $c_j=\int z^j\,d\mu$. Set $c_{-j}=\bar c_j$ and $T_k=(c_{j-i})_{0\le i,j\le k}$. Reject $T_n\not\succeq0$. For all remaining data define the $n\times n$ matrices

$$ B=T_{n-1},\qquad D=(c_{j-i+1})_{0\le i,j<n}. $$

If $T_n\succ0$, also set $S=B^{-1/2}DB^{-1/2}$. For $|u|=1$, the shortest closed arc **centered at $u$** supporting a compatible probability has half-angle

$$\alpha(u)=\arccos\lambda(u),\qquad \lambda(u)=\lambda_{\min}\big(\operatorname{Re}(\bar u S)\big),\qquad \operatorname{Re}M=(M+M^*)/2.$$

Put $\lambda_*=\max_{|u|=1}\lambda(u)$. The answer in energy units is $2\arccos(\lambda_*)/T$. At each optimizing center the extremal law is unique and has exactly $n+1$ positive atoms: the two arc endpoints and $n-1$ explicitly recoverable distinct interior sites. Which centers optimize depends on whether zero is outside, on the boundary of, or inside the numerical range of $S$. In particular, a shortest arc need not be a minor arc. For singular positive semidefinite data the unique law and the largest gap in its support give the answer without inverting $B$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): for the possibly unbounded generator let $\rho_v(J)=\langle v,P_A(J)v\rangle$. The pushforward of $\rho_v$ under $E\mapsto e^{-iTE}$ has moments $c_j=\int e^{-ijTE}\,d\rho_v(E)$ by bounded Borel calculus. Conversely a circle law supported on an arc of length $l<2\pi$ can be lifted along that arc to real energies in an interval of width $l/T$. Multiplication by energy in the resulting $L^2$ space, with constant unit vector, is a realization. An energy interval of width $W<2\pi/T$ wraps to an arc of length $TW$, so no shorter energy band can evade the arc constraint by assigning different periods to different atoms. Widths at least $2\pi/T$ do not improve a proper-arc realization. This concerns the minimum across realizations, not the width of an unknown original generator.

## Proof depends on

- [Toeplitz–Hausdorff theorem without completeness](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff-general.md): write $\mathcal L(z^j)=c_j$ for the linear functional on Laurent polynomials of degrees $-n$ through $n$. We first justify the support test, a form of classical truncated trigonometric moment feasibility. On the whole circle $T_n\succeq0$ is necessary and sufficient. For sufficiency, use the polynomial space of degrees $\le n$ with inner product $\mathcal L(\bar p q)$ after quotienting out null vectors. Multiplication by $z$ is an isometry from the classes of degree $\le n-1$ onto their shifted span by the Toeplitz identity. Extend it to a unitary on the whole finite-dimensional space by matching orthogonal complements of the same dimension. Its powers on the class of $1$ through order $n$ are the monomial classes; the spectral probability therefore gives the prescribed data.

**Testing a specified arc.** Let $0<\alpha<\pi$, $\lambda=\cos\alpha$ and $u$ be its unit center. The arc is $\operatorname{Re}(\bar u z)\ge\lambda$. The necessary and sufficient tests are

$$ T_n\succeq0,\qquad H_u-\lambda B\succeq0,\qquad H_u=\operatorname{Re}(\bar uD).$$

Necessity follows by testing all $|p(z)|^2$ through degree $n$ and all $(\operatorname{Re}(\bar u z)-\lambda)|p(z)|^2$ with $\deg p\le n-1$. For sufficiency use $z=u(1+ix)/(1-ix)$; the closed arc corresponds to $-b\le x\le b$, $b=\tan(\alpha/2)>0$. The rule

$$\Lambda\big((1+x^2)^n f(z(x))\big)=\mathcal L(f)$$

defines a moment functional on polynomials of degree $\le2n$: clearing denominators gives such a polynomial for each Laurent polynomial $f$, and the transformation is injective by restriction to the circle away from $-u$, hence bijective by equal dimension. It preserves complex conjugation on the real line. For each $k$, the polynomials $(1-ix)^k p(z(x))$, $\deg p\le k$, run through every complex polynomial of degree $\le k$, by the same reasoning. Since $\operatorname{Re}(\bar u z)-\lambda=(1+\lambda)(b^2-x^2)/(1+x^2)$, the two matrix tests say precisely

$$\Lambda(|P|^2)\ge0\quad(\deg P\le n),\qquad \Lambda((b^2-x^2)|Q|^2)\ge0\quad(\deg Q\le n-1).$$

To see directly that these suffice on the real interval, give classes of degree $\le n$ the positive semidefinite Gram form of $\Lambda$ and factor out its null space. In this Hilbert space let $H_0$ be the span of classes of degree $\le n-1$. Multiplication by $x/b$ on $H_0$ is a well-defined symmetric contraction into the whole space: $\|xQ\|^2\le b^2\|Q\|^2$ also ensures independence of representatives. Write its column as $(J,K)^{\mathsf T}$ in $H_0\oplus H_0^\perp$. Then $J=J^*$ and $K^*K\le I-J^2$. With $L=(I-J^2)^{1/2}$, the rule $Lh\mapsto Kh$ is a contraction on $\operatorname{ran}L$; extend by zero on its orthogonal complement to obtain $R:H_0\to H_0^\perp$ with $K=RL$. The matrix

$$\operatorname{diag}(I,R)\begin{pmatrix}J&L\\ L&-J\end{pmatrix}\operatorname{diag}(I,R^*)$$

is a self-adjoint contraction extending that column: the middle matrix is a self-adjoint unitary since $JL=LJ$. Multiplying the extension by $b$ gives a self-adjoint $X$ with spectrum in $[-b,b]$. Through order $n$, $X^j[1]=[x^j]$. Splitting each index through $2n$ as a sum of two indices at most $n$ shows its spectral measure at $[1]$ represents $\Lambda$ on all polynomials in question. Multiply this measure by $(1+x^2)^n$ and push forward by $z(x)$. The resulting arc measure represents $\mathcal L$ and has mass $c_0=1$. This argument includes singular Gram forms. For a zero-length arc only the single point is allowed, and for the full circle only the first test is needed.

**Fixed center and extraction.** In the positive definite case $B\succ0$. For nonzero $p$ of degree $\le n-1$, $\mathcal L((1\pm\operatorname{Re}(\bar uz))|p|^2)>0$ by writing it as $\mathcal L(|(1\pm\bar uz)p|^2)/2$. Thus $-B\prec H_u\prec B$ and the largest feasible threshold is $\lambda(u)\in(-1,1)$. At that threshold choose a nonzero vector of $\ker(H_u-\lambda(u)B)$ and use its entries in increasing powers as the coefficients of $p(z)$. The nonnegative function $(\operatorname{Re}(\bar u z)-\lambda(u))|p(z)|^2$ has integral zero in *every* realizing law supported on this arc. Its zero set there contains at most the two endpoints and $n-1$ other points. But every representing law has at least $n+1$ support points: otherwise a nonzero polynomial of degree $\le n$ vanishing on them contradicts $T_n\succ0$. Feasibility at the threshold forces both endpoints and exactly $n-1$ distinct interior roots, all of positive mass, including the case of no interior roots at $n=1$. Their weights are unique from the Vandermonde system for $c_0,\ldots,c_n$. This works for every fixed center, without supposing that the globally best center is unique.

**Selecting the centers.** Let $K=\{v^*Sv:\|v\|=1\}\subset\mathbb C$. It is compact by finite dimension and convex by Toeplitz–Hausdorff. The Rayleigh quotient gives $\lambda(u)=\min_{z\in K}\operatorname{Re}(\bar u z)$; the maximum over directions is attained by continuity. Equivalently $S$ is the matrix of the compressed multiplication-by-$z$ form on degree $\le n-1$ in Gram-normalized coordinates. There are three cases.

- For $0\notin K$, let $z_0$ be the nearest point of the convex set to zero. The projection inequality $\operatorname{Re}(\bar z_0(z-z_0))\ge0$ gives the optimum $\lambda_*=|z_0|$ at $u=z_0/|z_0|$. No other direction attains it since $\operatorname{Re}(\bar u z_0)\le |z_0|$ with equality only there.
- For $0\in\partial K$ the optimum is zero. Its centers are precisely all inward unit normals to supporting lines through zero, since such lines exist and every minimum is at most its value at zero. This includes lower-dimensional $K$ containing zero.
- For $0$ in the planar interior of $K$, let $r_0$ be the largest radius of a closed disk centered at zero and contained in $K$. Then $\lambda_*=-r_0$. Indeed $r_0$ is the minimum over unit directions of the upper support value, by the supporting half-plane description of $K$, and $\lambda(u)$ is minus that upper support value in direction $-u$. All optimizing centers $u$ are the inward normals to supporting lines tangent to that centered disk. This is a centered inradius, not an optimization over movable inscribed disks.

These directions and the fixed-center weights describe every shortest-arc realization on the circle. Lifting as above proves the ordinary bandwidth formula. Finally if $T_n$ is singular but positive semidefinite, a nonzero null polynomial of degree $\le n$ vanishes on the support of every representing law. List its distinct unit-circle roots, solve for weights there from the initial moments by Vandermonde inversion, and discard any zero weights. Whole-circle feasibility guarantees consistency and nonnegative weights; this recovers the unique finite law. The shortest arc length is $2\pi$ minus the longest cyclic gap between consecutive occupied sites, since the interior of a complementary gap cannot contain any mass. Every tied longest gap yields a minimizing complement. For one occupied site the gap is interpreted as $2\pi$ and the width is zero. Divide the resulting length by $T$ for the least energy width.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for spectral expectations; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary evolution. Moment feasibility is classical. The arc optimization, contraction-completion argument, center geometry and extremal-law extraction here are deductions from these inputs.
