# Approximating an operator by a product of two projections

Let $T$ be a bounded operator on a complex Hilbert space $H$. Its column and row supports are the closed subspaces $M=\overline{\operatorname{ran}T}$ and $N=\overline{\operatorname{ran}T^*}$, with orthogonal projections $P_M,P_N$. Measure the defect by

$$\Delta(T)=\|T^2-TT^*T\|.$$

The classical cubic recognition test says that $T$ is an **ordered** product of two orthogonal projections exactly when $\Delta(T)=0$. When the test passes, $T=P_M P_N$. Every factorization $T=PQ$ is obtained by taking

$$P=P_M+P_A,\qquad Q=P_N+P_C,$$

where $A,C$ are arbitrary mutually orthogonal closed subspaces of $(M+N)^\perp$. This includes $T=0$ and does not require closed range. The class of products is norm closed.

**Approximation without enlarging either support.** Require the approximating factors to satisfy $\operatorname{ran}P\subseteq M$ and $\operatorname{ran}Q\subseteq N$. Write the polar decomposition $T=UB$, $B=|T|$. For any $\tau>0$ set $E=\mathbf1_{[\tau,\infty)}(B)$. The choices $P=UEU^*$ and $Q=E$ satisfy

$$\|T-PQ\|\le\max\{\tau,\Delta(T)/\tau^2\}.$$

In particular the minimum *guaranteed* error at defect at most $\epsilon$ is exactly $\epsilon^{1/3}$, with prefactor one: the supremum over such $T$ of the infimum over the support-constrained factors has this value on any $H$ of dimension at least two. The upper bound is attained or improved by the displayed construction with $\tau=\epsilon^{1/3}$ for $\epsilon>0$; at zero use the exact factors. With the additional assumption $T\ne0$ and $B|_N\ge aI_N$ for $a>0$ (a lower bound on the nonzero singular spectrum), the full supports already give $\|T-P_M P_N\|\le\Delta(T)/a^2$, with best numerical constant one. The cube-root sharpness assertion concerns the **indicated supports**, not arbitrary moving subspaces.

**Rank budget.** For compact $T$ write $s_j(T)$ for its decreasing positive singular values with multiplicities, extended by zero when needed. Require each factor to have rank at most $r$, $r\ge1$, in addition to the support constraint. If $d_r(T)$ is the infimum of the resulting errors, then

$$s_{r+1}(T)\ \le\ d_r(T)\ \le\ \max\{\Delta(T)^{1/3},s_{r+1}(T)\}.$$

When the cubic test passes the infimum equals $s_{r+1}(T)$ and is attained. In the dimension-independent worst case both terms in the upper bound are sharp together: for compact contractions with $\Delta(T)\le\epsilon$, $s_{r+1}(T)\le v$, where $0\le\epsilon,v\le1$, the supremum of $d_r(T)$ is $\max\{\epsilon^{1/3},v\}$. It suffices to allow dimension $2(r+1)$ for the lower bounds.

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): all projections here are self-adjoint idempotents. Closed subspaces determine their orthogonal projections. A vector is orthogonal to every $Ty$ exactly when its adjoint image under $T^*$ is zero. Thus $M^\perp=\ker T^*$; applying the same argument to $T^*$ gives $N^\perp=\ker T$. Taking orthogonal complements recovers the closed supports, not necessarily the actual ranges. The two factors of an ordered product need not commute.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/polar-decomposition-of-closed-operators.md): the bounded partial isometry $U$ is zero on $N^\perp$ and is an isometry from $N=\overline{\operatorname{ran}B}$ onto $M$. Thus $U^*U=P_N$, $UU^*=P_M$. One has

$$T^2-TT^*T=U B(U-B)B,\qquad \Delta(T)=\|B(U-B)B\|,$$

since the outer $B$ has range in $N$. If $T=PQ$, then $TT^*T=PQQPPQ=PQPQ=T^2$. In the opposite direction, zero defect gives $\langle Bx,(U-B)By\rangle=0$ for all $x,y$. Density of $\operatorname{ran}B$ in $N$ gives $P_N U P_N=B$, and taking adjoints also gives $P_N U^*P_N=B$. Consequently $P_M P_N=UP_N U^*P_N=UB=T$. No inverse of $B$ on its range was used.

In any factorization $M\subseteq\operatorname{ran}P$ and $N\subseteq\operatorname{ran}Q$ by taking ranges and adjoints. For $x\in A:=\operatorname{ran}P\cap M^\perp$, $Qx=QPx=T^*x=0$. Hence $A$ is orthogonal to all of $\operatorname{ran}Q$, in particular to $N$. Likewise $C:=\operatorname{ran}Q\cap N^\perp$ is orthogonal to all of $\operatorname{ran}P$. This gives exactly the two orthogonal direct sums in the statement. Conversely every additional cross term in their product vanishes by these orthogonalities. Norm closedness follows because the cubic expression is norm continuous (multiplication and adjoint are continuous).
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral cutoff $E$ commutes with $B$, has range in $N$, and $B$ on $EH$ has bounded inverse of norm at most $1/\tau$ if that space is nonzero. Hence $UEU^*$ is an orthogonal projection with range $U(EH)$. Compressing the defect on both sides by $E$ and undoing $B$ on that subspace yields $\|E(U-B)E\|\le\Delta(T)/\tau^2$. The estimate is trivially true on an empty cutoff. Now

$$T-PQ=U(B-EU^*E).$$

The range of the operator in parentheses is contained in $N$, so the outer $U$ preserves the norm. In the decomposition $EH\oplus(1-E)H$ the operator in parentheses is block diagonal: its first block is the negative of the adjoint of $E(U-B)E$ restricted to $EH$, and the second is $B|_{(1-E)H}$. The norm is a **maximum**, not a sum. The second block costs at most $\tau$, proving the cutoff bound. For the gap estimate take $E=P_N$ and invert $B$ there with the stated lower bound; the discarded block is zero. The example $T=aP_0$ with $P_0$ a nonzero rank-one projection gives canonical error $|1-a|$ and defect $a^2|1-a|$; for $1/2<a<1$ the canonical choice is even the best supported choice since $0$ is the only alternative.

For the cube-root obstruction take orthonormal $u,v$ and $T=tuv^*$, meaning $x\mapsto t u\langle v,x\rangle$, $t>0$ with inner product linear in the second argument. Its supports are perpendicular, so **every** supported product is zero. But $T^2=0$, $TT^*T=t^2T$, giving error $t$ at defect $t^3$. Taking $t=\epsilon^{1/3}$ proves the lower bound. For comparison, when $0<t<1$ set $u_t=\sqrt{1-t^2}\,u+tv$. Dropping the column-support constraint allows the line projections onto $u_t$ and $v$: by [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md) their product is $u_t\langle u_t,v\rangle v^*=tu_t v^*$, with error $t\|u-u_t\|=t\sqrt{2-2\sqrt{1-t^2}}=O(t^2)$ as $t\downarrow0$. Thus this example is not an obstruction of cube-root order to the unrestricted problem.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): for compact $T$, $B$ is compact (apply the square root to the compact positive $T^*T$ in its eigenbasis). Take at most the first $r$ positive eigenvectors of $B$, stopping also before the first eigenvalue below $\Delta(T)^{1/3}$ when the defect is positive. The projection $E$ onto these vectors still commutes with $B$, including when a repeated eigenvalue is split by the rank limit. The same block argument applies; the discarded block has norm at most $\max\{s_{r+1}(T),\Delta(T)^{1/3}\}$. At zero defect take the first $r$ positive singular vectors without any threshold: $E(U-B)E=0$ by the exact recognition proof. Both constructed factors have rank at most $r$. For the lower bound, if $s_{r+1}>0$, any rank-at-most-$r$ product annihilates some unit vector in the span of the first $r+1$ right singular vectors. On that vector $T$ has norm at least $s_{r+1}$. The case $s_{r+1}=0$ needs no bound beyond nonnegativity.

For the joint minimax formula the scaled square-zero example has rank one, tail zero, and is a contraction when $\epsilon\le1$. Independently, in $r+1$ mutually orthogonal two-dimensional planes choose pairs of unit vectors with inner product $v$ (real). Let $P,Q$ project onto the direct sums of the first and second lines respectively. The compact contraction $T=PQ$ has zero defect and one singular value $v$ per plane when $v>0$, since on each plane its action is $K=vxy^*$ for unit $x,y$, giving $K^*K=v^2yy^*$ and $|K|=vyy^*$. Hence $s_{r+1}=v$; for $v=0$ use $T=0$. Each example satisfies both constraints, and taking the larger of their errors gives the asserted lower bound matching the construction. This does not require that the two obstructions occur in the same block or in a single prescribed operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), AMS Graduate Studies in Mathematics 157 (2014), §4.3, (4.30), (4.32)–(4.33), printed p. 138, the initial- and final-space description immediately before (4.34), and Theorem 4.10, (4.35), printed p. 139, for the absolute value and polar decomposition. Identifying the adjoint kernel with the orthogonal complement of the range is posed as an exercise in Problem 2.4, printed p. 76 (identity (2.21), p. 68). Computing the modulus of a rank-one operator is posed as an exercise in Problem 4.8, printed p. 139; only the modulus of the operator itself is used here. The classical cubic recognition test is proved here for completeness. The description of all exact factors, norm closure, quantitative cutoff, gap and rank bounds and sharpness constructions are deductions here.
