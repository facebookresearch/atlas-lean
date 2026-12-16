# Strict joint concavity of the lowest Robin eigenvalue on an interval

Fix $L>0$. For $p=(\alpha,\beta)\in\mathbb R^2$, let $\lambda(p)$ be the lowest eigenvalue of $-u''$ on $(0,L)$ with $u'(0)=\alpha u(0)$ and $u'(L)=-\beta u(L)$. Choose a real first eigenfunction $u_p$ normalized by $\int_0^L u_p^2=1$. The map $\lambda$ is continuously differentiable and strictly jointly concave on $\mathbb R^2$, with

$$
 \nabla\lambda(p)=\big(u_p(0)^2,u_p(L)^2\big)=:g(p).
$$

Both entries are strictly positive. More precisely, for every $p'\ne p$ the supporting-plane inequality is strict:

$$
 \lambda(p')<\lambda(p)+g(p)\cdot(p'-p).
$$

The boundary strengths may have either sign, and the assertions also hold where $\lambda(p)=0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use real Lebesgue $L^2(0,L)$. The trial space is $H^1(0,L)$, represented by absolutely continuous functions with square-integrable derivative; the endpoint values are those of this representative, not freely assigned values of an $L^2$ class.

## Proof depends on

- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): put $Q_p(u)=\|u^\prime\|_2^2+\alpha u(0)^2+\beta u(L)^2$. On the unit sphere in $L^2$, $|u(x)|^2\le L^{-1}+2\|u^\prime\|_2$: choose $y$ with $u(y)^2\le1/L$ and integrate $(u^2)^\prime$ from $y$ to $x$. Thus, uniformly on bounded parameter sets, $Q_p(u)\ge d^2-(|\alpha|+|\beta|)(L^{-1}+2d)$ for $d=\|u^\prime\|_2$. The infimum over unit trial functions is finite (the constant trial gives an upper bound), and any minimizing sequence has bounded derivatives. The functions are uniformly bounded and equicontinuous since $|u(x)-u(y)|\le d\sqrt{|x-y|}$. Extract a uniformly convergent subsequence by diagonal convergence on a countable dense set and equicontinuity. Its derivatives admit a weakly convergent subsequence in $L^2$: diagonalize their coefficients on a countable orthonormal basis; the limiting coefficients are square summable by the uniform bound, and finite-sum approximation gives weak convergence. Testing against interval indicators identifies the limit derivative by $u(x)-u(0)=\int_0^x u^\prime$. The limiting profile has norm one. Weak lower semicontinuity for the derivative norm and uniform convergence of the traces show it minimizes $Q_p$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): if $u$ is a minimizing unit profile and $\lambda=Q_p(u)$, differentiating the Rayleigh quotient along $u+\epsilon h$ gives $\int u^\prime h^\prime+\alpha u(0)h(0)+\beta u(L)h(L)=\lambda\int uh$ for every trial $h$. Set $w(x)=\alpha u(0)-\lambda\int_0^x u$. For $h(L)=0$, integration by parts shows $\int (u^\prime-w)h^\prime=0$. Since $h^\prime$ can be any $L^2$ function under this restriction, $u^\prime=w$ almost everywhere. Thus $u$ is classical with $-u^{\prime\prime}=\lambda u$ and the left boundary law; varying $h(L)$ gives the right law. Conversely every normalized eigenfunction has Rayleigh quotient equal to its eigenvalue by integration by parts. This identifies the attained infimum as the lowest eigenvalue.
- [Duhamel's formula (variation of constants)](../../ordinary-differential-equations/duhamel-variation-of-constants.md): uniqueness of Cauchy data for the two-dimensional constant-coefficient ODE implies any eigenfunction is nonzero at both endpoints: a zero value would also force zero derivative there. At a fixed eigenvalue the left condition leaves a single possible solution up to scale, so choose the normalized minimizer with $u_p(0)>0$. Testing at $p^\prime$ with $u_p$ gives the asserted affine upper bound. Equality would make $u_p$ a minimizer at both parameters. Subtracting the two left and the two right boundary laws forces $p=p^\prime$, because both endpoint values are nonzero. For two distinct parameter pairs, apply these strict bounds from an interior convex combination to each endpoint and take their weighted sum; the linear terms cancel, giving strict concavity. To differentiate, take $p_j\to p$. The constant trial uniformly bounds the minima above. The first compactness argument applies to $u_{p_j}$, and every subsequential limit minimizes $Q_p$: the change $Q_{p_j}-Q_p$ tends to zero on these profiles by boundedness of their traces, and testing with $u_p$ gives $\limsup_j\lambda(p_j)\le\lambda(p)$. Every extracted limit has nonnegative left endpoint and is therefore $u_p$ by simplicity and normalization. In particular $g(p_j)\to g(p)$. Testing in both directions gives $g(p+h)\cdot h\le\lambda(p+h)-\lambda(p)\le g(p)\cdot h$; continuity of $g$ gives the derivative and its continuity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=177), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.A, Theorems 4.A.1–2 and (4.A.24)–(4.A.26), printed p. 167, for coordinatewise monotonicity and the variational count using the Robin endpoint form. Proving simplicity for the separated Robin problem is posed as an exercise in Problem 1(e), printed p. 141 (problem stated on p. 140). The gradient, strict supporting-plane inequality and strict joint concavity are deductions here, not assertions of those theorems.
