# Closed operators from three resolvent intensities

Let $T$ be a closed densely defined operator on a nonzero complex Hilbert space $H$, with no symmetry assumption. At each of three known noncollinear points $z_0,z_1,z_2$ in its resolvent set, measure

$$I_j(x)=\|(T-z_jI)^{-1}x\|^2\qquad(x\in H).$$

These three **input-labeled** functions determine $T$, including its domain. They are not just the three operator norms of its resolvents. Even arbitrarily many shifts confined to one straight line can fail to distinguish two scalar operators.

**Range test and reconstruction.** Express the readings as $I_j(x)=\langle x,G_jx\rangle$, with the inner product linear in its second argument. The $G_j$ must be bounded nonnegative injective operators. If proposed functions do not have this form, reject them. For proposed $G_j$ of this form put $C_j=G_j^{1/2}$, $C=C_0$ and $d_j=z_j-z_0$. Apply these tests:

1. Require $\operatorname{ran}C_0=\operatorname{ran}C_1=\operatorname{ran}C_2$ as actual sets. Equivalently, for each $j=1,2$ require $a_jG_0\le G_j\le b_jG_0$ for some $0<a_j\le b_j<\infty$. Let $K_j$ be the unique bounded factor $C=C_j K_j$. Then $K_j$ is boundedly invertible.
2. For $j=1,2$ form the bounded operators and scalar

$$D_j=K_j^*K_j,\qquad E_j=I+|d_j|^2G_0-D_j,\qquad \Delta=d_1\bar d_2-d_2\bar d_1\ne0.$$

Compute $X=(\bar d_2 E_1-\bar d_1 E_2)/\Delta$. Require $XX^*=G_0$ and $\ker X=0$. This gives a unique unitary $U$ with $X=CU$.
3. Require that $U-\bar d_j C$ be onto for $j=1,2$. In this test the two operators are already bounded below, so one can instead test that their adjoints have zero kernel.

All the tests together are necessary and sufficient. The recovered base resolvent is $UC$, **not** $CU$. The recovered operator and its domain are

$$T=z_0 I+C^{-1}U^*,\qquad D(T)=U\operatorname{ran}C,\qquad D(T^*)=\operatorname{ran}C.$$

Here $C^{-1}$ is only defined on its actual range; that range need not be closed.

**Bounded-band stability.** At shifts $0,1,i$, for any two bounded candidates $T,S$ of norms at most $M$ with all three shifts in both resolvent sets, put $\epsilon=\max_j\|G_j(T)-G_j(S)\|$. Then

$$\|T-S\|\le 2(M+1)^4\epsilon.$$

More generally a fixed noncollinear triple admits the bound $2(|d_1|+|d_2|)(M+\max_j|z_j|)^4\epsilon/|\Delta|$. Neither bound assumes commutation between the candidates or their Gram operators. At $0,1,i$ no uniform Lipschitz constant smaller than $(M^2-1)^2/2$ works for $M>1$, even in one dimension. Thus the power four is necessary; the numerical upper constant is not asserted optimal.

## Depends on

- [Closedness of a partial linear map](../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): closedness is closedness of the graph on the stated domain. A resolvent point means that $T-zI:D(T)\to H$ is bijective with bounded everywhere-defined inverse $R_z$. In particular $R_z$ is injective and has dense range $D(T)$, but need not be bounded below.
- [Adjoint of a bounded operator between Hilbert spaces](../hilbert-adjoint-operator.md): each reading gives the quadratic form of the bounded Gram operator $R_j^*R_j$ for $R_j=(T-z_jI)^{-1}$. The cross term $\langle R_jx,R_jy\rangle$ follows by expanding the four readings on $x+y,x-y,x+iy,x-iy$: the first difference divided by four gives its real part and the last difference divided by minus four gives its imaginary part. Thus the input labels determine all matrix coefficients and $G_j$ is unique. Unit-vector readings suffice by homogeneity. For raw proposed readings one may polarize in this way and check that the result is a bounded sesquilinear form with the proposed diagonal and a nonnegative injective representing operator.

## Proof depends on

- [Douglas' lemma: range inclusion iff factorization](range-le-iff-exists-factorization.md): when the actual ranges agree, Douglas factorization in both directions gives bounded $K_j,L_j$ satisfying $C=C_jK_j$ and $C_j=CL_j$. Injectivity of $C$ and $C_j$ gives $K_jL_j=L_jK_j=I$ and makes each factor unique. Equivalently, $K_j=C_j^{-1}C$ with the inverse applied only after the range inclusion has been checked. Replacing the ranges by closures here would lose all information: the closures of the ranges of positive injective operators are already $H$.
- [Douglas' lemma: range inclusion iff majorization](range-le-iff-majorization.md): since $C_j,C$ are self-adjoint, the squared norm comparisons in the range inclusion criterion are precisely comparisons of $G_j=C_j^2$ and $G_0=C^2$ in quadratic-form order. Applying that criterion in both directions proves the equivalence in step 1.
- [Polar decomposition of a closed densely defined operator](../../spectral-theory/polar-decomposition-of-closed-operators.md): for genuine data write $R_j=U_j C_j$ in polar form. Both $R_j$ and $R_j^*$ are injective with dense range, so the partial isometry $U_j$ is unitary. In particular $R_j^*=C_j U_j^*$ has range exactly $\operatorname{ran} C_j$. The resolvent-adjoint identity $R_j^*=(T^*-\bar z_j I)^{-1}$ identifies all these ranges with $D(T^*)$. For clarity, for a bounded, injective, dense-range $R$, a vector $y$ belongs to $D((R^{-1})^*)$ with adjoint value $w$ exactly when $\langle y,v\rangle=\langle w,Rv\rangle$ for every $v$, that is, $y=R^* w$. This gives $(R^{-1})^*=(R^*)^{-1}$ including domains; adding a bounded scalar does not change the adjoint domain, since adding or subtracting its inner-product functional preserves continuity there; its coefficient is conjugated. Also $y\in\ker R^*$ exactly when $\langle y,Rv\rangle=0$ for all $v$, so $\ker R^*=(\operatorname{ran}R)^\perp$. This proves the needed range and adjoint identities in the present setting.

Set $U=U_0$. On $\operatorname{ran}C$ we have $T^*-\bar z_0 I=UC^{-1}$. Apply $T^*-\bar z_j I$ to $Cx$. Its norm is $\|(U-\bar d_j C)x\|$ by the base formula, but also $\|U_j C_j^{-1} Cx\|=\|K_jx\|$ by the formula at $z_j$. Polarization gives

$$D_j=(U-\bar d_j C)^*(U-\bar d_j C),\qquad E_j=d_j CU+\bar d_j U^*C.$$

These are two real-linear equations for the operator $CU$ and its adjoint; eliminating the latter gives exactly $X$ in step 2. In particular $XX^*=C^2$ and $\ker X=0$. Conversely these two conditions make the left polar factorization $X=|X^*|U=CU$ possible with $U$ unitary, since $X$ and $X^*$ are injective. It is unique since $C$ is injective. For genuine data each $U-\bar d_j C=(T^*-\bar z_j I)C$ is onto because $C$ maps onto $D(T^*)$. This proves necessity without treating the inverse of a Gram operator as everywhere defined.
- [The adjoint of a partial linear map](../../spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md): to prove sufficiency, let the tests pass. Set $T=z_0 I+(UC)^{-1}$ on $U\operatorname{ran} C$. This domain is dense; swapping the coordinates in the closed graph of the bounded injective $UC$ gives the closed graph of its inverse, and addition of a bounded scalar shift preserves closedness. At $z_0$ the resolvent is $UC$ with the prescribed Gramian and $T^*=\bar z_0 I+UC^{-1}$ on $\operatorname{ran} C$ by the adjoint argument above.

Let $B_j=U-\bar d_j C$. Because $E_1,E_2$ are self-adjoint and $\bar\Delta=-\Delta$, substitution of the formula for $X$ and its adjoint yields $d_j X+\bar d_j X^*=E_j$ for both $j$. Expanding $B_j^*B_j$ therefore gives exactly $D_j$. The latter is $K_j^*K_j$ for boundedly invertible $K_j$, so $B_j$ is bounded below. Its range is closed, but a closed range need not be the whole space. Step 3 now makes $B_j$ boundedly invertible. On the actual adjoint domain $T^*-\bar z_j I=B_j C^{-1}$, whose bounded inverse is $C B_j^{-1}$. Equivalently, $T-z_jI=C^{-1}B_j^*$ on exactly the required domain: $B_j^*y=U^*y-d_jCy$ belongs to $\operatorname{ran}C$ if and only if $U^*y$ does. Since $B_j^*$ is boundedly invertible, the inverse is $R_j=(B_j^{-1})^*C$, and

$$R_j^*R_j=C(B_j^*B_j)^{-1}C=C K_j^{-1}(K_j^{-1})^* C=C_j^2.$$

In the last equality $C K_j^{-1}=C_j$ is self-adjoint. Thus the constructed operator gives all of the proposed readings. Necessity forced its base resolvent $UC$, which forces both the action and the range domain of $T$. In contrast, for shifts on a common line take any scalar $t$ off that line and its mirror image $t'$ across the line. All measured distances $|t-z|=|t'-z|$ agree and neither scalar equals a measured shift. The scalar resolvent readings $|t-z|^{-2}|x|^2$ coincide, but $t\ne t'$.
- [Adjoint preserves the operator norm](norm-adjoint.md): on the bounded band all $G_j$ are themselves boundedly invertible and $H_j(T)=G_j(T)^{-1}=(T-z_j I)(T-z_j I)^*$. Hence $\|H_j(T)\|\le(M+|z_j|)^2$, and similarly for $S$. The inverse difference identity bounds $\|H_j(T)-H_j(S)\|$ by $(M+\max_j|z_j|)^4\epsilon$, irrespective of the resolvent norms. The measured quantities

$$V_j(T)=(|z_j|^2-|z_0|^2)I-H_j(T)+H_0(T)=\bar d_j T+d_j T^*,\qquad j=1,2,$$

cancel the common $TT^*$ term. Writing $K=(M+\max_j|z_j|)^4\epsilon$, each difference $V_j(T)-V_j(S)$ has norm at most $2K$. Solving these two equations for $T-S$ uses coefficients of moduli $|d_2|/|\Delta|$ and $|d_1|/|\Delta|$, yielding the general estimate and its $0,1,i$ specialization. The error used here is equivalently the supremum of absolute squared-reading discrepancies on unit vectors, maximized over the shifts, since the Gram differences are self-adjoint.

For $M>1$ take $T=M$, $S=-M$ as scalars. Shifts $0$ and $i$ see no difference. The discrepancy at $1$ is $(M-1)^{-2}-(M+1)^{-2}=4M/(M^2-1)^2$, and the operator distance is $2M$. Their ratio proves the lower bound and the sharp growth order claimed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), §2.4, (2.69)–(2.73), printed p. 83, for the resolvent definition and conjugate-shift adjoint rule; and [§4.3, Theorem 4.10](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), (4.35) and the initial- and final-space description preceding (4.34), printed p. 139, for polar decomposition. Proving the sesquilinear polarization identity is posed as an exercise in Problem 0.22, (0.55), printed p. 25. Identifying the actual range of an operator with the range of the modulus of its adjoint is posed as an exercise in Problem 4.7, printed p. 139; applied here to a bounded adjoint resolvent. Taking the adjoint of a sum with a bounded summand is posed as an exercise in Problem 2.2, printed p. 76; only the scalar shift is needed. Identifying the adjoint kernel with the orthogonal complement of the range is posed as an exercise in Problem 2.4, printed p. 76 (identity (2.21), p. 68). The three-shift reconstruction and range test, scalar ambiguity and conditioning estimates are deductions here.
