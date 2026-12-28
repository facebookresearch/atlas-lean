# A bounded intertwiner carries the domain of each Borel function into the other

Let $A_1$ and $A_2$ be self-adjoint operators on a separable complex Hilbert space $H$. Suppose a bounded linear map $B:H\to H$ sends $D(A_1)$ into $D(A_2)$ and satisfies $BA_1x=A_2Bx$ for $x\in D(A_1)$. For every Borel function $f:\mathbb R\to\mathbb C$ one has

$$
B\bigl(D(f(A_1))\bigr)\subseteq D(f(A_2)),\qquad Bf(A_1)x=f(A_2)Bx\quad (x\in D(f(A_1))).
$$

For bounded $f$ the equality is between operators defined on all of $H$. For unbounded $f$ the assertion is the operator inclusion $Bf(A_1)\subseteq f(A_2)B$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): boundedness is with respect to the Hilbert norm; $B$ is not required to be unitary or injective.
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): self-adjointness refers to equality with the Hilbert adjoint on the full adjoint domain. Since $B$ is everywhere defined, $Bf(A_1)$ starts on $D(f(A_1))$, whereas $f(A_2)B$ starts wherever $Bx\in D(f(A_2))$.
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): with $P_j$ the spectral measure of $A_j$, put $\mu_{j,v}(E)=\|P_j(E)v\|^2$. The domain condition is $\int |f|^2\,d\mu_{j,v}<\infty$ and bounded cutoffs of $f$ define $f(A_j)v$ by a norm limit. For complex $f$ use the same cutoff and norm identity as for its real and imaginary parts.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): supplies the spectral measure $P_j$ of $A_j$ and the operators $f(A_j)$ in the statement. In the proof, write $R_j(z)=(A_j-zI)^{-1}$ for $z=\pm i$. For $y\in H$, $R_1(z)y$ lies in the first domain, so $(A_2-zI)BR_1(z)y=By$. Applying $R_2(z)$ gives $BR_1(z)=R_2(z)B$ for both signs. The spectral theorem identifies these resolvents with the functions $r_z(t)=1/(t-z)$ of $A_j$.

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): on the one-point compactification of $\mathbb R$ the functions $r_i$ and $r_{-i}$ extend by zero at infinity, are complex conjugates, and separate points. The unital algebra they generate is uniformly dense. Intertwining passes to sums, products and uniform limits by the bounded spectral calculus. In particular $Bg(A_1)=g(A_2)B$ for $g\in C_0(\mathbb R)$.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): fix $x\in H$. Approximate a bounded Borel $f$ in $L^2(\mu_{1,x}+\mu_{2,Bx})$ by smooth compactly supported functions, treating the real and imaginary parts separately. This single approximating sequence works on both sides by the spectral norm identity, hence yields the bounded Borel equality. Now take arbitrary $f$, $x\in D(f(A_1))$, and $f_n=f\,1_{\{|f|\le n\}}$. The identity $f_n(A_2)Bx=Bf_n(A_1)x$ shows the right side converges in norm. In particular its norms are bounded. Their squares are $\int_{\{|f|\le n\}}|f|^2\,d\mu_{2,Bx}$, so monotone convergence gives $Bx\in D(f(A_2))$. Taking the two norm limits proves the asserted inclusion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, Problem 4.6, printed p. 138. Passing from an intertwining relation on operator domains to the corresponding relation for every Borel function is posed as an exercise in Problem 4.6. Compare the resolvent and approximation argument in Lemmas 4.4–4.5, (4.20) and (4.22)–(4.24), pp. 135–136; for the spectral norm identity and unbounded cutoff domains see §3.1, (3.18) and (3.26)–(3.28), pp. 102–103.
