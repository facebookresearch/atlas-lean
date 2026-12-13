# Interval diffusion coefficients from high-mode nodal grids

Fix a finite interval $[a,b]$ with $a<b$ and a known strictly positive weight $r\in C^2[a,b]$. In the Dirichlet equation

$$-(pu')'+qu=\lambda r u,\qquad u(a)=u(b)=0,$$

the unknowns are a strictly positive $p\in C^2[a,b]$ and a real $q\in C[a,b]$. For a sequence of nonzero real eigenfunctions observe only their **complete ordered zero grids**, endpoints included. Label a row $a=x_{n,0}<\cdots<x_{n,n}=b$ by its observed number $n$ of gaps. Assume these counts tend to infinity; consecutive modes, eigenfunction amplitudes and eigenvalues are not required.

Define the optical length and its normalized coordinate by

$$ L=\int_a^b\sqrt{r/p}\,dx,\quad Y(x)=L^{-1}\int_a^x\sqrt{r/p}\,ds,\quad X=Y^{-1}.$$

The linear interpolants through $(j/n,x_{n,j})$ converge uniformly to $X$. Thus the limiting quantiles give the entire function $Y$, although they do not give $L$. On $[0,1]$ put

$$ \chi(t)=\sqrt{r(X(t))X'(t)},\qquad Q(t)=L^2\frac{q(X(t))}{r(X(t))}+\frac{\chi''(t)}{\chi(t)},\qquad \bar Q=\int_0^1Q(t)\,dt,\qquad S(t)=\int_0^t(Q(v)-\bar Q)\,dv.$$

Let $y_{n,j}=Y(x_{n,j})$ and $\ell_{n,j}=y_{n,j+1}-y_{n,j}$. The two limits below are uniform along the observed rows, including the cells next to the endpoints:

$$\max_{0\le j<n}\ \sup_{y_{n,j}\le t\le y_{n,j+1}}\left|2\pi^2n^2(n\ell_{n,j}-1)-(Q(t)-\bar Q)\right|\longrightarrow0,$$

$$\max_{0\le j\le n}\left|2\pi^2 n^2(x_{n,j}-X(j/n))-X'(j/n)S(j/n)\right|\longrightarrow0.$$

The first limit recovers the centered potential from gap lengths after transforming the observed knots. The second uses the displacements of the **individual physical knots** and recovers the primitive with the indicated Jacobian.

For two such operators on the same weighted interval, compare complete grids along any common sequence of gap counts $n\to\infty$ and put $d_n=\max_j|x_{n,j}-\widetilde x_{n,j}|$. Then $d_n\to\|X-\widetilde X\|_\infty$. If $X=\widetilde X$, there is the sharper limit

$$2\pi^2 n^2 d_n\longrightarrow \|X'(S-\widetilde S)\|_\infty.$$

In particular $d_n=o(n^{-2})$ forces $\widetilde p=cp$, $\widetilde q=cq+dr$ with constants $c>0,d\in\mathbb R$. Conversely this change gives exactly the same family of grids. The order $O(n^{-2})$ alone does not force that equivalence. Exact grids determine just this affine class; knowing the associated eigenvalues $\lambda_n$ along the same subsequence fixes both constants and hence $p,q$. These statements concern exact asymptotics; differentiating a noisy quantile estimate is not claimed to be stable.

## Depends on

- [Sine basis functions on $[0, 1]$](../green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): the reference grid has $n$ equal gaps on $[0,1]$, the zeros of $\sin(n\pi t)$ including both ends. We count intervals, not interior zeros. Only the comparison sine is assumed known; the observed functions need not be sinusoids in either coordinate.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the eigenfunction and its flux $(u,pu')$ solve a continuous linear initial-value system on the closed interval. A zero with zero derivative would force the solution to vanish identically. All zeros, including the Dirichlet endpoints, are therefore simple, there is no accumulation even at either endpoint, and on each open nodal interval we may choose a sign making the eigenfunction positive.

Use $t=Y(x)$ and write $v(t)=u(X(t))$. The identity $X'=L\sqrt{p(X)/r(X)}$ gives $p(X)/X'=\chi^2/L^2$. Hence multiplication of the original equation by $L^2X'$ gives $-(\chi^2v')'+L^2q(X)X'v=L^2\lambda\chi^2v$, where derivatives here are in $t$. Setting $w=\chi v$ uses $(\chi^2v')'=\chi w''-\chi''w$ and gives $-w''+Qw=\Lambda w$ with $\Lambda=L^2\lambda$. This fixes the weight factor in the effective potential directly. The change preserves the weighted norm because $\chi^2=r(X)X'$. Since $\chi>0$, it takes all the zeros, in order, exactly to the knots $y_{n,j}$.
- [Second derivative of a Dirichlet sine eigenfunction](../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): on one transformed gap $J=[v_0,v_1]$ of length $\ell$, take $w>0$ in its interior after a sign change and use $h(t)=\sin(\pi(t-v_0)/\ell)$. Both vanish at both ends and $-h''=(\pi/\ell)^2h$. Integration by parts twice gives the exact cell eigenvalue identity

$$\Lambda_n=\frac{\pi^2}{\ell^2}+q_{n,j},\qquad q_{n,j}=\frac{\int_J Qwh\,dt}{\int_J wh\,dt}\in[\min_J Q,\max_J Q].$$

The denominator is strictly positive. A shortest gap has length at most $1/n$, and a longest gap has length at least $1/n$. Applying the identity to these two gaps shows $|C_n|\le M$, where $C_n=\Lambda_n-\pi^2n^2$ and $M=\|Q\|_\infty$. No numbering theorem is used in this estimate.
- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): solving the cell identity for the gap gives

$$n\ell_{n,j}=\left(1+\frac{C_n-q_{n,j}}{\pi^2 n^2}\right)^{-1/2}=1+\frac{q_{n,j}-C_n}{2\pi^2 n^2}+O_M(n^{-4}).$$

Indeed for all sufficiently large $n$ the Taylor increment has absolute value at most $2M/(\pi^2n^2)\le1/2$, and the second derivative is bounded on that fixed range. All constants in the cell estimate are independent of $j$ and the chosen row with that gap count. In particular $\ell_{n,j}=1/n+O_M(n^{-3})$ and summation gives $y_{n,j}=j/n+O_M(n^{-2})$ uniformly. Thus $x_{n,j}=X(j/n)+O(n^{-2})$ using bounded $X'$ for this model, and the physical grid interpolants converge uniformly by continuity of $X$.

Let $q_n^\flat$ equal $q_{n,j}$ on the reference cell $[j/n,(j+1)/n)$, with the last value at one. From any point of that cell to any point of the corresponding transformed gap the distance is at most $1/n+O_M(n^{-2})$. The cell-average bound and uniform continuity of $Q$ thus give $\|q_n^\flat-Q\|_\infty=o(1)$. Averaging the Taylor expansion over $j$, using $\sum_j\ell_{n,j}=1$, yields $C_n=n^{-1}\sum_jq_{n,j}+O_M(n^{-2})\to\bar Q$. Substituting in the expansion proves the gap limit on the actual transformed gaps too, since $|q_{n,j}-Q(t)|$ there is bounded by the oscillation of $Q$ on a gap of uniformly vanishing length.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): summing only the first $j$ gaps now gives

$$2\pi^2n^2(y_{n,j}-j/n)=\int_0^{j/n}(q_n^\flat(t)-C_n)dt+O_M(n^{-2})=S(j/n)+o(1),$$

uniformly, since the integration length is at most one. The derivative $X'$ is uniformly continuous and $|y_{n,j}-j/n|=O_M(n^{-2})$. Applying the fundamental theorem of calculus to $X$ gives the physical displacement expansion with remainder $o(n^{-2})$, uniformly even for knots near either boundary. This is why the Jacobian multiplies the cumulative limit and must not be dropped when comparing physical grids.

For two operators, take maxima after the uniform expansions. The maximum of samples of a continuous function on the meshes $j/n$ tends to its supremum norm; this proves the first comparison and, after cancellation of the common $X$, the scaled comparison. An $o(n^{-2})$ discrepancy first forces $X=\widetilde X$, then $S=\widetilde S$ since $X'>0$. Differentiating the latter gives $\widetilde Q-Q$ constant. Because $L^2p=r/(Y')^2$ and $\chi$ is known from $X,r$, one gets $\widetilde p=cp$ with $c=L^2/\widetilde L^2$, and $\widetilde q=cq+dr$ with $d=(\widetilde Q-Q)/\widetilde L^2$. Conversely with those coefficient relations the equation for every Dirichlet eigenfunction is unchanged after replacing $\lambda$ by $c\lambda+d$; the regular Dirichlet domain is unchanged as well since multiplication of the leading coefficient by a positive constant preserves the flux regularity condition. Both constants really are invisible to nodes. If the eigenvalues are known, $L=\lim_n n\pi/\sqrt{\lambda_n}$ since $C_n$ is bounded, and $\bar Q=\lim_n(L^2\lambda_n-\pi^2 n^2)$. The gap limit supplies the remaining $Q-\bar Q$. Recover $p$ by the displayed expression for $L^2p$ and $q(X(t))=r(X(t))[Q(t)-\chi''(t)/\chi(t)]/L^2$.
- [Dirichlet eigenvalues of the Laplacian on the unit interval](../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md): the scale distinction is already sharp on $[0,1]$ with $p=r=1$, comparing $q=0$ and $\widetilde q(x)=x$. Both have $X(t)=t$, while $S=0$ and $\widetilde S(t)=(t^2-t)/2$, so $2\pi^2 n^2 d_n\to 1/8$. The potentials are not related by a constant shift. To verify there are matching rows rather than assume a common enumeration, for any fixed continuous $Q$ shoot the normalized equation at energy $k^2$ from $w(0)=0,w'(0)=1$. Write $(w,w'/k)=R(\sin\theta,\cos\theta)$ with $R>0$, $\theta(0)=0$. Differentiation gives $\theta'=k-Q\sin^2\theta/k$. For $k^2>M$ it is strictly increasing and $|\theta(1)-k|\le M/k$. Its endpoint depends continuously on $k>0$: on a compact positive range the phase equation is uniformly Lipschitz in $\theta$ and its right side uniformly Lipschitz in $k$; the integrated difference inequality gives a bound $C|k-k'|e^C$ for phases on $[0,1]$ (iterate the Volterra inequality and sum the exponential series). At $k=n\pi-1$ and $n\pi+1$ the endpoint phases bracket $n\pi$ for all large $n$. The intermediate value theorem therefore gives a Dirichlet row with exactly $n$ gaps. In the free case the row is the usual $n$th sine grid. The proof therefore uses no convention for the starting eigenvalue index. It does require consecutive zeros within each row: on a gap formed by skipping zeros the sign argument for the cell average would no longer apply.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.2), printed p. 217, for the differential expression and weighted space; Theorem 9.1, printed pp. 218–219, for initial-value uniqueness. Transforming the Sturm–Liouville equation to Liouville normal form is posed as an exercise in Problem 9.4, printed pp. 222–223. The unit-length normalization and its effective potential are computed above. The inverse nodal limits, uniform cell estimates, sharp two-model comparison and identification of the affine constants are deductions here.
