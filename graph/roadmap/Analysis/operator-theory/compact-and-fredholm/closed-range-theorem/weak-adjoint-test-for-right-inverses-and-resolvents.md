# What the weak adjoint test proves about a proposed resolvent

Let $A$ be a densely defined closed operator on a nonzero separable complex Hilbert space $H$. Fix $z\in\mathbb C$, write $T=A-zI$, and let $C$ be a linear core for $T^*$ in its graph norm. A bounded operator $R:H\to H$ satisfies

$$
\langle T^*v,Ry\rangle=\langle v,y\rangle\qquad(v\in C,\ y\in H)
$$

if and only if $R(H)\subseteq D(T)$ and $TR=I$. Thus a passing $R$ is the resolvent $(A-zI)^{-1}$ if and only if $\ker T=\{0\}$. The weak test alone need not certify this.

Put $m=\inf\{\|T^*v\|:v\in D(T^*),\ \|v\|=1\}$. A bounded operator passing the test exists exactly when $m>0$. In that case there is a unique right inverse $S$ taking values in $(\ker T)^\perp$. It selects the minimum-norm solution of $Tx=y$ for each $y$ and has the smallest possible operator norm, namely $1/m$. All other bounded right inverses have the form $S+K$ with $K$ bounded and $K(H)\subseteq\ker T$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): inner products are linear in their second argument. The adjoint of $T$ is $A^*-\bar z I$ on $D(A^*)$; the resolvent requires a two-sided inverse on the indicated domains.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): core density lets each $v\in D(T^*)$ be approximated by $v_j\in C$ with both $v_j\to v$ and $T^*v_j\to T^*v$. Thus the test extends from $C$ to the full adjoint domain.

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): $T$ is closed and densely defined, so $T^{**}=T$. With $y$ fixed, the test on $D(T^*)$ says precisely that $Ry\in D(T^{**})$ and $T^{**}Ry=y$. Conversely a right inverse gives the test by the adjoint definition. It already gives surjectivity, leaving exactly injectivity to decide whether it is a resolvent.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/hilbert-adjoint-operator.md): if the test holds, then $R^*T^*v=v$ and hence $1\le\|R\|m$. Conversely if $m>0$, the rule $V(T^*v)=v$ is well-defined, bounded, and has norm $1/m$ on $\operatorname{ran}T^*$ by the definition of the infimum. Extend it by continuity to the closure of that range and by zero on the orthogonal complement. Then $S=V^*$ has norm $1/m$ and satisfies the test, since $VT^*v=v$.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): the complement of $\operatorname{ran}T^*$ is $\ker T$: orthogonality means membership in $D(T^{**})$ with value zero. Since $V$ vanishes there, $Sy$ is orthogonal to $\ker T$. Any other solution differs from it by a kernel vector, so the Pythagorean identity gives uniqueness of the pointwise minimum. Subtracting two bounded right inverses gives the stated operator family; adding any such $K$ really preserves both the domain condition and the equation.
- [Left inverse of the unilateral shift](../../shift-toeplitz-hankel/unilateral-shift/backward-comp-shift.md): for $z=0$ take $A$ the backward shift on $\ell^2(\mathbb N_0)$ and $R$ the forward shift. Their product $AR=I$ passes every weak test, but $Ae_0=0$, so zero is not in the resolvent set.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), AMS Graduate Studies in Mathematics 157 (2014), §6.5, Problem 6.17, printed p. 179, and its use for a parameter already in the common resolvent set in the proof of Lemma 6.30, p. 178. Identification of a resolvent by the adjoint pairing is posed as an exercise in Problem 6.17. Lemma 2.4(i)–(ii), pp. 73–74, gives the double-adjoint step. The statement above separates what the identity proves at an arbitrary parameter from the extra injectivity required there; the least-norm inverse and sharp lower bound are deductions.
