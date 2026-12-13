# Directional smoothing for diffusion with linear drift

Let $B$ be a real $d\times d$ matrix and $Q=CC^\top$ with $C$ any real $d\times l$ matrix. Let $S(t)$ solve

$$\partial_t u+(Bx)\cdot\nabla u=\operatorname{tr}(Q\nabla^2u),\qquad u(0)=f\in L^2(\mathbb R^d,dx).$$

The measure is ordinary Lebesgue measure, not an invariant Gaussian measure. For $t>0$, the energy needed by the linear control system $\dot y=By+Cw$ to reach $v$ from zero is

$$\mathcal E_t(v)=\inf_{y(0)=0,\ y(t)=v}\int_0^t |w(s)|^2ds,\qquad G_t=\int_0^t e^{sB}CC^\top e^{sB^\top}\,ds.$$

Take the infimum over square-integrable controls and assign $+\infty$ to an unreachable target. For each integer $k\ge1$ and fixed real spatial direction $v$, the exact operator norm of the repeated output derivative $\partial_v^k=(v\cdot\nabla)^k$ is

$$\|\partial_v^k S(t)\|_{2\to2}=e^{t\operatorname{tr}B/2}\left(\frac{k}{2e}\,\mathcal E_t(v)\right)^{k/2}.$$

Here $e$ is the base of the natural logarithm. In a reachable direction $\mathcal E_t(v)=v^\top G_t^+v$, where $G_t^+$ inverts $G_t$ on its range and is zero on its kernel. An infinite right-hand side means that no bounded derivative estimate holds, already on data with smooth compactly supported Fourier transform. For $v=0$ the norm is zero. Every finite positive norm above can be approached by frequency-localized data.

The leading small-time constant depends on more than the dimension of the reachable space. Put $E_{-1}=0$, $E_j=\sum_{i=0}^j\operatorname{ran}(B^i C)$ and $E=E_{d-1}$. Decompose $E$ orthogonally into its nonzero layers $H_j=E_j\cap E_{j-1}^\perp$, with projections $P_j$ and largest index $m$. If $E=0$ there are no nonzero reachable directions. Otherwise define on $E$ the positive definite block matrix $M$ by

$$A_j=P_j B^j C/j!,\qquad M_{ij}=\frac{A_iA_j^\top}{i+j+1}:H_j\longrightarrow H_i.$$

For $0\ne v\in E$, write $J=\max\{j:P_jv\ne0\}$ and $c(v)=(P_Jv)^\top M^{-1}P_Jv>0$. Then $t^{2J+1}\mathcal E_t(v)=c(v)+O(t)$, with an explicit bound below. In particular

$$t^{k(J+1/2)}\|\partial_v^k S(t)\|_{2\to2}\longrightarrow \left(\frac{k}{2e}c(v)\right)^{k/2}.$$

The inverse is of the **whole** graded matrix $M$ on $E$, not just its diagonal block for $H_J$.

## Depends on

- [Controllability Gramian](gramian.md): use Euclidean coordinates and transpose for the control system. Variation of constants from the zero state gives the endpoint map $L_t w=\int_0^t e^{(t-s)B}Cw(s)ds$. Its product with its adjoint is $L_t L_t^*=G_t$ by substituting $s\mapsto t-s$.
- [Kalman subspace](kalman-subspace.md): the Kalman subspace $E$ is invariant under $B$ by the [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md): $B^dC$ is a linear combination of the earlier powers applied to $C$. If some $E_j=E_{j-1}$, that space is already invariant by the recursive definition, so no later layers appear. Each $A_j$ maps onto $H_j$: its range is the projection of the last summand of $E_j$ onto the orthogonal complement of $E_{j-1}$ in $E_j$.
- [Moore Penrose](../../../LinearAlgebra/not-yet-classified/moore-penrose/moore-penrose.md): for a real symmetric positive semidefinite matrix the Moore–Penrose inverse used here reciprocates its positive eigenvalues and leaves its zero eigenvalues at zero. This distinction matters even at positive time when $E$ is a proper subspace.

## Proof depends on

- [Quadratic form of the Gramian](inner-gramian-apply.md): for real $z$, $z^\top G_t z=\int_0^t |C^\top e^{sB^\top}z|^2ds$. It vanishes precisely when the continuous integrand vanishes identically. Analyticity in $s$ then gives $C^\top(B^\top)^j z=0$ for all $j$, equivalently $z\perp E$. Conversely orthogonality to $E$ suffices since $E$ is invariant under the exponential. Thus $\operatorname{ran}G_t=E$ for every $t>0$.
- [The reachable set from zero is the range of the controllability Gramian](reachable-set-equals-range-of-the-gramian.md): the endpoint $L_t w$ always lies in $E$. For $v\in E$, the control $w_*=L_t^*G_t^+v$ actually reaches $v$ since $G_t G_t^+v=v$. Every other control reaching it is $w_*+h$ with $h\in\ker L_t$, orthogonal to $w_*$. Thus its least squared norm is $\|w_*\|^2=v^\top G_t^+v$, giving both the exact energy interpretation and the infeasibility statement for $v\notin E$.
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): write $u(t,x)=h(t,e^{-tB}x)$. The transport term cancels under this change of variables and $h$ solves the spatially constant diffusion equation with matrix $e^{-tB}Qe^{-tB^\top}$. Use unitary angular Fourier variables, so one derivative multiplies by $i\xi$. Integrating the scalar Fourier equation for $h$ and changing variables back gives

$$\widehat{S(t)f}(\xi)=e^{t\operatorname{tr}B}\exp(-\xi^\top G_t\xi)\,\widehat f(e^{tB^\top}\xi).$$

Indeed multiplication on both sides of $\int_0^t e^{-sB}Qe^{-sB^\top}ds$ by $e^{tB}$ and its transpose gives $G_t$. The formula holds first for Schwartz data by differentiation and Fourier integration by parts. The Jacobian is $\det(e^{tB})=e^{t\operatorname{tr}B}$, as is seen by triangularizing $B$ over the complex numbers and taking the product of the exponentials of its diagonal entries. Let $\mathcal F_-$ and $\mathcal F_+$ be the normalized Fourier transforms with opposite signs. Each is an isometry by Plancherel since the change of sign reflects the frequency variable. On Schwartz pairs [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md) gives $\langle\mathcal F_-f,h\rangle=\langle f,\mathcal F_+h\rangle$, so by density $\mathcal F_-^*=\mathcal F_+$. Thus $\mathcal F_-^*\mathcal F_-=I$ and $\mathcal F_-\mathcal F_-^*=\mathcal F_+^*\mathcal F_+=I$. In particular the smooth frequency packets used below are transforms of actual initial data.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the transformed formula extends boundedly to $L^2$ by Plancherel and the linear change of variables; it gives a strongly continuous evolution since the dilations converge strongly at zero (first on continuous compactly supported Fourier data, then by density) and the multipliers converge strongly to one by dominated convergence. It solves the equation in distributions by approximation. Uniqueness in $C_t L^2_x$ follows in the moving coordinates by testing the spatial Fourier equation on compact frequency sets, where its smooth integrating factor and inverse are bounded on finite time intervals; the initial value determines the product there. The semigroup law follows by uniqueness or splitting the integral for $G_t$. For fixed $t$ the pullback on Fourier data, multiplied by $e^{t\operatorname{tr}B/2}$, is unitary. Thus the weighted drift factor outside the derivative multiplier is $e^{t\operatorname{tr}B/2}$, with the remaining norm equal to the essential supremum over $\xi$ of $|v\cdot\xi|^k e^{-\xi^\top G_t\xi}$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): on the reachable subspace, $|v\cdot\xi|\le (v^\top G_t^+v)^{1/2}(\xi^\top G_t\xi)^{1/2}$ by Cauchy–Schwarz applied to the positive square root and its inverse there. Maximizing $y^{k/2}e^{-y}$ gives $y=k/2$. For $v\in E\setminus\{0\}$ the frequency $\xi_*=\sqrt{k/(2\mathcal E_t(v))}\,G_t^+v$ attains both scalar bounds. Taking the pulled-back Fourier data to be normalized smooth bumps supported in shrinking balls about $\xi_*$ proves sharpness by continuity. For $v\notin E$ choose $z\in\ker G_t$ with $v\cdot z\ne0$. At frequencies $nz$ there is no exponential damping; balls about those points yield data with arbitrarily large derivative norms by continuity. The prescription for the pulled-back data corresponds via an invertible linear change of variables to genuine initial data in both constructions.
- [Norm of the exponential is bounded by the exponential of the norm](../../operator-algebras/exponential-limits-and-the-lie-trotter-formula/norm-exp-le-exp-norm.md): for $0<t\le1$ define $D_t=\sum_j t^{j+1/2}P_j$ on $E$ and $M_t=D_t^{-1}(G_t|_E)D_t^{-1}$. Substitution $s=tr$ gives $M_t=\int_0^1 F_t(r)F_t(r)^\top dr$ with $F_t(r)=\sum_j t^{-j}P_j e^{trB}C$. Since $P_j B^iC=0$ for $i<j$, its leading term is $F(r)=\sum_j r^j A_j$. Put $b=\|B\|$, $U=\sum_j\|A_j\|$ and $V=e^b\|C\|\sum_j b^{j+1}/(j+1)!$, using Euclidean operator norms, the sums running over the nonzero layers. The exponential series remainder gives $\|F_t(r)-F(r)\|\le tV$ uniformly for $0\le r\le1$: each layer’s tail from order $j+1$ is bounded after division by $t^j$ by $t e^b\|C\| b^{j+1}/(j+1)!$. Hence

$$\|M_t-M\|\le tK,\qquad K=2UV+V^2,\qquad M=\int_0^1 F(r)F(r)^\top dr.$$

Integrating the powers of $r$ gives exactly the stated blocks. If $x^\top M x=0$ on $E$, the polynomial $F(r)^\top x$ is identically zero. Its degree-$j$ coefficient is $A_j^\top P_j x$, which can vanish only if $P_jx=0$ by surjectivity onto $H_j$. Thus $M>0$ on $E$, even when $G_t$ on the ambient space is singular. Write $\mu=\lambda_{\min}(M)>0$. For $tK\le\mu/2$, $\|M_t^{-1}\|\le2/\mu$ and the inverse difference identity yields $\|M_t^{-1}-M^{-1}\|\le2Kt/\mu^2$.

For $v\ne0$ as in the statement write $v_t=t^{J+1/2}D_t^{-1}v=\sum_{j\le J}t^{J-j}P_jv$. Orthogonality gives $\|v_t\|\le\|v\|$ and $\|v_t-P_Jv\|\le t\|v\|$. Using $t^{2J+1}\mathcal E_t(v)=v_t^\top M_t^{-1}v_t$ and the inverse comparison therefore gives

$$\big|t^{2J+1}\mathcal E_t(v)-c(v)\big|\le tH_v,\qquad H_v=(2K/\mu^2+2/\mu)\|v\|^2.$$

This is uniform for $0<t\le1$, $tK\le\mu/2$, and gives the derivative asymptotic by the exact norm. More explicitly put $a=k/2$, $b_0=|\operatorname{tr}B|/2$. If also $tH_v\le c(v)/2$, the absolute error of the rescaled derivative norm from $(k/(2e))^a c(v)^a$ is at most

$$t\left(\frac{k}{2e}\right)^a e^{b_0}\left[b_0 c(v)^a+a H_v\max\{(c(v)/2)^{a-1},(3c(v)/2)^{a-1}\}\right].$$

This follows by the scalar mean-value inequality on $[c(v)/2,3c(v)/2]$ and the exponential bound. For example $B=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$ and $Q=\operatorname{diag}(0,1)$ give $G_t=\left(\begin{smallmatrix}t^3/3&t^2/2\\t^2/2&t\end{smallmatrix}\right)$. Its inverse has diagonal entries $12/t^3$ and $4/t$. Thus in the kinetic equation with drift $x_2\partial_{x_1}$, one derivative in the transported coordinate has sharp norm $\sqrt{6/e}\,t^{-3/2}$ and one in the directly diffused coordinate has sharp norm $\sqrt{2/e}\,t^{-1/2}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=195), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2, Theorems 5.2.2(iii) and 5.2.3(iii), printed pp. 184–186, for the unitary Fourier normalization and the derivative rule; Remark 5.2.A.1, (5.2.A.1), printed p. 189, for an invertible linear spatial change. Proving the adjoint/inverse Fourier identities is posed as an exercise in Problem 1(a), printed p. 195; their multidimensional counterparts are posed as an exercise in Problem 7(a), printed p. 197. The drift-diffusion norm, its minimum-control-energy interpretation, singular-direction obstruction, graded small-time constants and sharpness constructions are deductions here.
