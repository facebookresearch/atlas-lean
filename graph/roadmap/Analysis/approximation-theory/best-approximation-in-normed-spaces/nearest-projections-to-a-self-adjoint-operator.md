# The operator-norm distance from a self-adjoint operator to the orthogonal projections

Let $A$ be a bounded self-adjoint operator on a nonzero separable complex Hilbert space $H$, and write $E$ for its spectral measure. Among **all** orthogonal projections $Q$ on $H$, not just those commuting with $A$, the minimum distance in operator norm is

$$
 d=\min_{Q=Q^*=Q^2}\|A-Q\|=\max_{\lambda\in\sigma(A)}\min\{|\lambda|,|1-\lambda|\}.
$$

One minimizer is $P=E([1/2,\infty))$, with no gap or eigenvalue assumption at $1/2$. It need not be the only minimizer: when $A=I/2$, every orthogonal projection attains the minimum.

For a positive contraction $0\le A\le I$, the idempotence defect alone determines the distance exactly:

$$
 d=\frac{1-\sqrt{1-4\|A-A^2\|}}{2}.
$$

## Depends on

- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/projection-valued-measures.md): $E(B)$ is an orthogonal projection for every Borel set $B$. For a unit vector $x$, the measure $\mu_x(B)=\|E(B)x\|^2$ has total mass one.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): use the spectral resolution of $A$. Each $\lambda\in\sigma(A)$ has $E((\lambda-\eta,\lambda+\eta))\ne0$ for every $\eta>0$: otherwise the bounded function equal to $(s-\lambda)^{-1}$ outside that interval and zero inside it would give a two-sided inverse of $A-\lambda I$. Conversely, at any real resolvent point $t$ put $c=1/\|(A-tI)^{-1}\|$. On all of $H$ one has $\|(A-tI)x\|\ge c\|x\|$. On the spectral range for $(t-c/2,t+c/2)$ the spectral norm identity bounds it by $(c/2)\|x\|$, hence this range is zero. A countable subcover of such intervals shows $E(\mathbb R\setminus\sigma(A))=0$.
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): write $m(s)=\min(|s|,|1-s|)$. For any orthogonal projection $Q$, its range and kernel are orthogonal, so for every unit $x$ and real $\lambda$, $\|(\lambda I-Q)x\|^2=(\lambda-1)^2\|Qx\|^2+\lambda^2\|(I-Q)x\|^2\ge m(\lambda)^2$. At a spectral point choose a unit $x$ in the nonzero spectral range for $(\lambda-\eta,\lambda+\eta)$. Then $\|(A-\lambda I)x\|\le\eta$, giving $\|A-Q\|\ge m(\lambda)-\eta$ by the triangle inequality. Let $\eta\downarrow0$ and maximize over the compact nonempty spectrum. This rules out improvements by noncommuting $Q$. For $A=I/2$ the same orthogonal decomposition gives norm $1/2$ for every choice of $Q$.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): for $P=E([1/2,\infty))$ the squared residual on a unit $x$ is $\|(A-P)x\|^2=\int |s-\mathbf1_{[1/2,\infty)}(s)|^2\,d\mu_x(s)=\int m(s)^2\,d\mu_x(s)$. Spectral concentration bounds this by $\max_{\sigma(A)}m^2$, proving attainment. For $0\le A\le I$ the spectrum lies in $[0,1]$: the preceding unit vectors in shrinking spectral intervals have expectations tending to their spectral center, and all their expectations lie in $[0,1]$. For $g(s)=s(1-s)$ the norm of $g(A)$ is $\max_{\sigma(A)}g$. Indeed the squared spectral integral bounds it above, and unit vectors supported in shrinking intervals at a maximizer give the reverse bound by continuity of $g$. Now $g(s)=m(s)(1-m(s))$ on $[0,1]$. Since $y(1-y)$ increases on $[0,1/2]$, $\|A-A^2\|=d(1-d)$ with $0\le d\le1/2$. Solving this quadratic gives the stated formula, including both endpoints.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=122), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.3, (1.29), printed p. 50, for the idempotence and symmetry of an orthogonal projection. In §3.1, Theorem 3.7, (3.55), and Corollary 3.8, (3.56), printed p. 110, characterize spectral points by their nonzero neighborhood projections and give concentration on the spectrum. The minimum over arbitrary projections, the threshold minimizer, and the exact defect law are deductions here.
