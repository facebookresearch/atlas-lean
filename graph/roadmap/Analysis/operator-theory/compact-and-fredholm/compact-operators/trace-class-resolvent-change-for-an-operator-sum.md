# A Hilbert–Schmidt test for the resolvent change of a self-adjoint operator sum

Let $A,B$ be self-adjoint on a separable complex Hilbert space. Suppose $D(A)\subseteq D(B)$ and $\|Bu\|\le a\|Au\|+b\|u\|$ there for some $a,b\ge0$. Assume the operator sum $S=A+B$ on $D(A)$ is self-adjoint. Write $D=|B|^{1/2}$, $J=\operatorname{sgn}(B)$ and $R_T(z)=(T-zI)^{-1}$. If $DR_A(z_0)$ is Hilbert–Schmidt for one $z_0\in\rho(A)$, then $DR_A(z)$ is Hilbert–Schmidt for every $z\in\rho(A)$ and $DR_S(w)$ is Hilbert–Schmidt for every $w\in\rho(S)$.

At every common resolvent point $z$, the resolvent difference is trace class. More explicitly,

$$
 R_S(z)-R_A(z)=-\bigl(DR_S(\bar z)\bigr)^* J\,DR_A(z).
$$

The test is on the square root of $|B|$ times a **single** unperturbed resolvent. No lower bound on $A$ or smallness of $a$ is assumed; self-adjointness on the common operator domain is a hypothesis.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the inverses are bounded operators on the full Hilbert space, with range the domain of the relevant self-adjoint operator. In particular both resolvents map into $D(A)$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral calculus for $B$ gives $D$, the bounded sign $J$ (zero on the kernel), and $\langle v,Bu\rangle=\langle Dv,JDu\rangle$ for $u,v\in D(B)$. The inner product is linear in its second variable.
- [Trace-class operators on an arbitrary Hilbert space](../../spectral-theory/trace-class-and-traces/trace-class-operators.md): the trace-class conclusion says that the sum of the singular values of the bounded difference is finite. Hilbert–Schmidt means that the squared norms of the images of an orthonormal basis have finite sum.

## Proof depends on

- [Open mapping theorem for Fréchet spaces](../../../banach-spaces/duality-and-weak-topologies/f-spaces/open-mapping-frechet.md): for $T=A$ or $S$ and $w\in\rho(T)$ the operator $(A-z_0 I)R_T(w)$ is everywhere defined because $D(T)=D(A)$. It is closed because $R_T(w)$ is bounded and $A-z_0 I$ is closed. The closed graph theorem makes this change of factor bounded. Consequently $DR_T(w)=DR_A(z_0)(A-z_0 I)R_T(w)$ is Hilbert–Schmidt by the ideal estimate. This also works at points of $\rho(S)$ outside $\rho(A)$.
- [The trace-class ideal and its basis-independent cyclic trace](../../spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md): for $z$ in the intersection the ordinary resolvent identity gives $R_S(z)-R_A(z)=-R_S(z)BR_A(z)$. Pair this identity against two vectors, use $R_S(z)^*=R_S(\bar z)$ and apply the quadratic-form factorization of $B$ above to the two resolvent images, which belong to $D(B)$. The middle factor $J$ is bounded, both outer factors are Hilbert–Schmidt, and the product of two Hilbert–Schmidt factors is trace class. The linked trace ideal concerns bounded operators, not a formal product of the unbounded square roots.

## Expansion

- Prove that for a bounded operator $A$ and a Hilbert–Schmidt operator $K$ on $H$, the product $AK$ is Hilbert–Schmidt with $\|AK\|_2\le\|A\|\,\|K\|_2$ (Teschl, 2014, §6.3, Corollary 6.13, (6.26), p. 167).
- Prove that for a bounded operator $A$ and a Hilbert–Schmidt operator $K$ on $H$, the product $KA$ is Hilbert–Schmidt with $\|KA\|_2\le\|A\|\,\|K\|_2$ (Teschl, 2014, §6.3, Corollary 6.13, (6.26), p. 167).
- Prove that the product $K_1K_2$ of two Hilbert–Schmidt operators on $H$ is [trace class](../../spectral-theory/trace-class-and-traces/trace-class-operators.md) with $\|K_1K_2\|_1\le\|K_1\|_2\,\|K_2\|_2$ (Teschl, 2014, §6.3, Lemma 6.14, (6.27), p. 167).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=185), AMS Graduate Studies in Mathematics 157 (2014), §6.4, Problem 6.15, printed p. 173. The all-parameter, perturbed-resolvent and trace-class assertions are posed as an exercise in Problem 6.15. The square-root factorization in the resolvent identity is also displayed for form sums in §6.5, (6.48), p. 178; the Schatten ideal and product estimates are §6.3, Corollary 6.13 and Lemma 6.14, (6.26)–(6.27), p. 167.
