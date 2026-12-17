# First-order norm loss under repeated compression of a unitary evolution

Let $A$ be bounded and self-adjoint on a separable complex Hilbert space, and let $P$ be an orthogonal projection with nonzero range $K$. On $K$ write $G=PA|_K$, $V(s)=e^{-isG}$ and $W(h)=Pe^{-ihA}|_K$. Let $B=(I-P)A|_K$, the part of $A$ taking the retained subspace into its orthogonal complement. For $t\in\mathbb R$ and $n\ge1$ put $S_n=W(t/n)^n$. The accumulated squared-norm loss has the following expansion on $K$:

$$
 I_K-S_n^*S_n=\frac{t^2}{n}\int_0^1 V(st)^*B^*B V(st)\,ds+R_n(t).
$$

The integral is in operator norm. For each $T\ge0$, with $M=\|A\|$, the remainder satisfies

$$
 \sup_{|t|\le T}\|R_n(t)\|\le\frac{2(MT)^3+(MT)^4}{n^2}.
$$

For a unit input $v\in K$ the integrand in the leading loss coefficient is $\|BV(st)v\|^2$, not generally the constant $\|Bv\|^2$. At any fixed $t\ne0$ its integral vanishes exactly when $BG^jv=0$ for all integers $j\ge0$. In that case $S_nv=V(t)v$ for every $t$ and $n$: no squared norm is lost at any step.

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): $K$ is closed, and $I-P$ projects onto $K^\perp$. Thus $A|_K=G+B$ is an orthogonal decomposition of its outputs. The compression $G$ is self-adjoint on $K$, with $\|G\|,\|B\|\le M$.

## Proof depends on

- [The unitary exponential of a self-adjoint operator](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): write $U(h)=e^{-ihA}$ and $C(h)=(I-P)U(h)|_K$. Unitarity and orthogonality give $I_K-W(h)^*W(h)=C(h)^*C(h)$ exactly. The norm derivative of $U$ is $-iAU$, so $\|U(h)-I\|\le M|h|$. Integrating once more gives $\|U(h)-I+ihA\|\le M^2h^2/2$, also for negative $h$. The same estimates hold for $V$ on $K$. It follows that $\|C(h)\|\le M|h|$, $\|C(h)+ihB\|\le M^2h^2/2$, and $\|W(h)-V(h)\|\le M^2h^2$. Subtracting the two adjoint products and using the sum of the two factor norms gives $\|C(h)^*C(h)-h^2 B^*B\|\le M^3|h|^3$.
- [Telescoping estimate for differences of powers in a normed ring](norm-pow-sub-pow-le.md): set $h=t/n$ and abbreviate $W=W(h)$. Both step operators are contractions, so $\|W^j-V(jh)\|\le jM^2h^2$. The exact loss telescopes to $\sum_{j=0}^{n-1}(W^j)^*C(h)^*C(h)W^j$. Substituting $h^2B^*B$ costs at most $nM^3|h|^3$ in norm. Replacing each $W^j$ on both sides of this positive operator by $V(jh)$ costs at most $2h^2 M^2\sum_{j<n}jM^2h^2\le n^2 M^4h^4$. Finally $s\mapsto V(st)^*B^*BV(st)$ is Lipschitz with constant $2M^3|t|$, by the unitary increment bound. Its average at the $n$ left endpoints differs from the integral by at most $M^3|t|/n$ (integrate the distance to the left endpoint of each subinterval). Multiplying by $nh^2$ and adding the three estimates proves the uniform remainder.
- [First-order Taylor remainder bound for the exponential](norm-exp-sub-one-sub-id-le.md): because $G$ is bounded, its exponential is given by a norm-convergent power series. If the nonnegative continuous function $s\mapsto\|BV(st)v\|^2$ integrates to zero on $[0,1]$ for $t\ne0$, it vanishes there. All one-sided derivatives at zero of $BV(st)v$ therefore vanish, giving $BG^jv=0$ in every degree. Conversely these identities annihilate the whole series, so $BV(s)v=0$ for all real $s$. Moreover $AG^jv=G^{j+1}v$; induction gives $A^jv=G^jv$. The two exponential series then agree on $v$. In particular $U(s)v=V(s)v\in K$ for all $s$, and at every intermediate step the projection fixes the propagated vector. This proves the exact no-loss claim.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1, printed pp. 145–146, for the unitary exponential and its generator derivative. The proof of Theorem 5.11 in §5.3, printed p. 155, uses a telescoping difference of powers for an uncompressed product. The repeated compression, its accumulated loss, the uniform remainder and the exact zero-loss criterion are deductions here, not conclusions of those theorems.
