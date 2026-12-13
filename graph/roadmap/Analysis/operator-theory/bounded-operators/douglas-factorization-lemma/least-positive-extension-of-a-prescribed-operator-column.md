# Least positive extension of a prescribed operator column

Let $M$ be a closed subspace of a complex Hilbert space $H$, $J:M\to H$ its inclusion, and $T:M\to H$ bounded. The prescribed column is the **entire** action $AJ=T$, not merely the compression $J^*AJ=B$, where $B=J^*T$. Operator inequalities are in quadratic-form order, and “positive” includes zero.

A bounded positive $A:H\to H$ with $AJ=T$ exists exactly when $B\ge0$ and $T^*T\le cB$ for some finite $c\ge0$. In that case let $R=\overline{\operatorname{ran}B^{1/2}}\subseteq M$, and define $K:R\to H$ by continuous extension of $K(B^{1/2}x)=Tx$. Then

$$
 L(T)=KK^*,\qquad \|L(T)\|=\min\{c\ge0:T^*T\le cB\}.
$$

Here $L(T)$ is the **least** positive extension in operator order and has smallest possible operator norm. All bounded positive extensions are $L(T)+J_\perp D J_\perp^*$, with $J_\perp:M^\perp\to H$ the inclusion and $D$ any bounded positive operator on $M^\perp$.

For real numbers $a<b$, a self-adjoint completion with $a I_H\le A\le b I_H$ exists exactly when

$$
 B=B^*,\qquad \left\|T-\tfrac{a+b}{2}J\right\|\le\tfrac{b-a}{2}.
$$

When these conditions hold, the solutions are precisely the whole closed order interval with endpoints $a I_H+L(T-aJ)$ and $b I_H-L(bJ-T)$. No inverse of $B$, or of either shifted compression, is required. For $a=b$ the only possibility is $T=aJ$ and $A=a I_H$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md): all norms here are bounded-operator norms, with $M$ carrying the inherited Hilbert norm. Positivity of $B$ means it is self-adjoint on $M$ and $\langle x,Bx\rangle\ge0$ for every $x\in M$.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): use the bounded Hilbert adjoints between the indicated spaces and inner products linear in the second variable. In particular $J^*J=I_M$, $JJ^*$ is the orthogonal projection onto $M$, and $J_\perp J_\perp^*=I_H-JJ^*$.
- [Positive square roots are unique](../../../operator-algebras/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md): $B^{1/2}$ denotes the nonnegative square root, with the same convention for a positive completion on $H$. It is unique, so the construction does not involve a choice of factor.

## Proof depends on

- [Positive elements are the squares of positive elements](../../../operator-algebras/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): suppose $A\ge0$ extends the column. Then $B=J^*AJ\ge0$. The positive square root exists; conjugating $\|A\|I_H-A\ge0$ by $A^{1/2}$ yields $A^2\le\|A\|A$. Compression to $M$ gives $T^*T=J^*A^2J\le\|A\|B$, proving necessity.
- [Douglas' lemma: majorization gives a norm-bounded factor](exists-factorization-of-majorization.md): the condition on the column is a norm majorization. We construct its factor directly, including the possibly different source and target spaces. Put $V:M\to R$, $Vx=B^{1/2}x$. Then $\|Tx\|^2\le c\langle x,Bx\rangle=c\|Vx\|^2$. Thus $Vx\mapsto Tx$ is well-defined even if $V$ is not injective, is linear, and has norm at most $\sqrt c$. For a limit $Vx_j\to y\in R$, the images $Tx_j$ are Cauchy by the estimate, and any two such approximating sequences give the same limit. This defines the unique bounded $K$ on $R$, with $KV=T$. For $x,z\in M$,

$$
 \langle Jx,KVz\rangle=\langle x,Bz\rangle=\langle Vx,Vz\rangle.
$$

Since $V(M)$ is dense in $R$, this proves $K^*J=V$. Consequently $L(T)=KK^*\ge0$ and $L(T)J=KV=T$. In particular the bound was sufficient without requiring $V(M)$ itself to be closed.
- [Adjoint preserves the operator norm](norm-adjoint.md): $\|KK^*\|=\|K\|^2$: the upper bound follows from $\|K^*\|=\|K\|$, and $\|K^*h\|^2=\langle h,KK^*h\rangle\le\|KK^*\|\|h\|^2$ gives the reverse. The least admissible $c$ is $\|K\|^2$, since the defining inequality is precisely $\|K Vx\|^2\le c\|Vx\|^2$ on a dense subspace. Equivalently it is the supremum of $\|Tx\|^2/\langle x,Bx\rangle$ over positive denominators, with empty supremum zero in the feasible case. Zero denominators must have $Tx=0$; they cannot simply be ignored when testing feasibility.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for any other bounded positive completion $A$, the prescription $W(Vx)=A^{1/2}Jx$ is an isometry on $V(M)$ since the squared norms are both $\langle x,Bx\rangle$. It therefore extends to an isometry $W:R\to H$, by the same Cauchy-sequence argument. The operators $A^{1/2}W$ and $K$ agree on $V(M)$ because $AJx=Tx$, so they agree on $R$. Now $WW^*$ is the orthogonal projection onto the closed image of $W$. In particular $\|W^*h\|\le\|h\|$ (also by the inner-product bound against unit vectors). Thus

$$
 KK^*=A^{1/2}WW^*A^{1/2}\le A.
$$

This proves leastness among *all* positive extensions. The positive difference $A-L(T)$ kills $M$; by self-adjointness its range is orthogonal to $M$. Hence it is exactly the compression to $M^\perp$ extended by zero, as in the parametrization. Every displayed choice of $D\ge0$ conversely preserves the column and positivity.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): for a bounded self-adjoint $A$ the band constraint is equivalent, by the real spectral calculus, to $\|A-mI_H\|\le r$ with $m=(a+b)/2$ and $r=(b-a)/2$. Restricting to $M$ proves the column norm inequality and $B=J^*AJ=B^*$. Conversely these two necessary conditions give $(T-mJ)^*(T-mJ)\le r^2 I_M$. Expanding and using $m^2-r^2=ab$ yields $T^*T-(a+b)B+ab I_M\le0$. Rearrangement in the two directions gives, with $d=b-a>0$,

$$
 (T-aJ)^*(T-aJ)\le d(B-aI_M),\qquad
 (bJ-T)^*(bJ-T)\le d(bI_M-B).
$$

Both compressed operators on the right are nonnegative. The one-sided construction therefore gives positive completions of each shifted column, each of least norm at most $d$. In particular $A_-=aI_H+L(T-aJ)$ and $A_+=bI_H-L(bJ-T)$ are themselves band-feasible. Every band solution lies above $A_-$ and below $A_+$ by the two leastness statements, so $A_-\le A_+$. For any self-adjoint $A$ between them, $0\le A-A_-\le A_+-A_-$ and the last difference kills $M$. Testing on $Jx$ gives $\|(A-A_-)^{1/2}Jx\|^2=0$, so also $AJ=A_-J=T$. The band constraints follow from the endpoints. This proves that no operator inside the interval is extraneous. As a consequence, if $B=B^*$ then a self-adjoint completion with norm exactly $\|T\|$ exists: take the band $[-\|T\|,\|T\|]$ and use that restriction cannot increase the norm.

For an example where closure matters, include $M=\ell^2$ as the first summand of $H=\ell^2\oplus\ell^2$. Set $Be_j=j^{-2}e_j$ for $j\ge1$ and $Tx=(Bx,B^{1/2}x)$. The range of $B^{1/2}$ is dense but not closed: it contains the finite sequences but not $(1/j)_{j\ge1}$. Here $Kz=(B^{1/2}z,z)$ on all of $\ell^2$. Thus $L(T)$ has diagonal blocks $B,I$ and off-diagonal blocks $B^{1/2}$, and its norm is $\|K\|^2=2$. In contrast, keeping $B$ and replacing the lower column entry by $Ce_j=j^{-1/2}e_j$ gives a bounded column with injective positive compression but no bounded positive completion: the majorization quotient on $e_j$ is $j^{-2}+j$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.3, (4.30)–(4.33), printed pp. 138–139, for the operator absolute value, its norm identity and construction of the polar isometry from the range of the absolute value. The majorization criterion for a prescribed column, its least positive completion and norm, the parametrization, and the two-sided order interval are deductions here.
