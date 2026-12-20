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

When the cubic test passes the infimum equals $s_{r+1}(T)$ and is attained. On any $H$ with $\dim H\ge 2(r+1)$ both terms in the upper bound are sharp together: for compact contractions $T$ on $H$ with $\Delta(T)\le\epsilon$, $s_{r+1}(T)\le v$, where $0\le\epsilon,v\le1$, the supremum of $d_r(T)$ is $\max\{\epsilon^{1/3},v\}$.

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): all projections here are orthogonal projections, and the closed supports $M,N$ determine $P_M,P_N$.
- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): the statement's approximants use the polar decomposition $T=UB$ with $B=|T|$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): defines the spectral projection $E=\mathbf1_{[\tau,\infty)}(B)$ in the statement.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): applied to the compact positive operator $|T|$, it gives the singular values $s_j(T)$ of a compact $T$ used in the rank-budget clause.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)
- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Expansion

A good expansion links:

- a page for the exact recognition test alone: $T$ is a product $PQ$ of two orthogonal projections exactly when $T^2=TT^*T$, and then $T=P_MP_N$;
- a page describing all factorizations $T=PQ$ by the subspaces $A,C$;
- a page stating $\ker T^*=(\operatorname{ran}T)^\perp$ for a bounded operator on a complex Hilbert space (posed as an exercise in Teschl, Problem 2.4, printed p. 76);
- a page defining the singular values of a compact operator on a complex Hilbert space as the positive eigenvalues of $|T|$, with $|T|$ compact when $T$ is;
- a page computing the modulus of a rank-one operator (posed as an exercise in Teschl, Problem 4.8, printed p. 139), in the form $|t\,uv^*|=t\,vv^*$ for unit vectors $u,v$ and $t>0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), AMS Graduate Studies in Mathematics 157 (2014), §4.3, (4.30), (4.32)–(4.33), printed p. 138, the initial- and final-space description immediately before (4.34), and Theorem 4.10, (4.35), printed p. 139, for the absolute value and polar decomposition. The main result is derived here.
