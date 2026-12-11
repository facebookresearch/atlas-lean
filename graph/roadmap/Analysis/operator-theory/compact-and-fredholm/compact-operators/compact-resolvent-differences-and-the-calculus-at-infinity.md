# Compact resolvent differences persist at every common resolvent point and under the continuous calculus vanishing at infinity

Let $A,B$ be closed, densely defined operators in the same separable complex Hilbert space $H$. Write $R_T(z)=(T-zI)^{-1}$ for the bounded inverse on $H$ when $z\in\rho(T)$, the resolvent set of $T$. Assume $R_A(z)-R_B(z)$ is compact at one point $z\in\rho(A)\cap\rho(B)$; compact means the image of the unit ball has compact closure.

Then $R_A(w)-R_B(w)$ is compact for **every** $w\in\rho(A)\cap\rho(B)$. If, in addition, $A$ and $B$ are self-adjoint, then $f(A)-f(B)$ is compact for every $f\in C_0(\mathbb R;\mathbb C)$, that is, every continuous function with $f(t)\to0$ as $|t|\to\infty$. Here $f(A)$ and $f(B)$ are the bounded operators given by their spectral calculi. The compactness hypothesis is about the difference: neither resolvent need itself be compact.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the domains of the two operators can be different; self-adjointness is required only in the functional-calculus conclusion.
- [Closedness of a partial linear map](../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): closedness is with respect to the graph of each operator.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability is part of the Hilbert-space convention here.
- [Coefficientwise grading of functions vanishing at infinity](../../../not-yet-classified/zero-at-infty/zero-at-infty.md): use the scalar function space with the supremum norm and vanishing at infinity; no grading is needed.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the bounded functions in the spectral calculus of a self-adjoint operator act on the entire Hilbert space.

## Proof depends on

- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): write $D(z)=R_A(z)-R_B(z)$ and $h=w-z$. The resolvent identity for each operator gives $D(w)=(I+hR_B(w))D(z)(I+hR_A(w))$. The factors on either side of $D(z)$ are bounded, so the ideal property transfers compactness without interchanging any $A$ and $B$ factors.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md): for self-adjoint $A,B$ the bounded spectral calculi preserve products and adjoints. The functions whose calculus difference is compact are a star subalgebra: for products, write their difference as $(f(A)-f(B))g(A)+f(B)(g(A)-g(B))$. Supremum-norm convergence gives operator-norm convergence of the calculi, so this subalgebra is closed.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): take $w=i$ in the first assertion. The closed subalgebra contains the resolvent coordinate $t\mapsto1/(t-i)$ and its conjugate. Lemma 4.4 gives density in $C_0(\mathbb R)$; its proof applies Stone–Weierstrass on the one-point compactification and removes the constant term.

## Expansion

Attach the first resolvent identity for closed partial operators, the supremum-norm bound for the bounded spectral calculus, and the density of the resolvent-coordinate star algebra in the continuous functions vanishing at infinity (Lemma 4.4), as used in the proof of Lemma 6.21.

## Related topics

- [Ordered first resolvent identity](../../../not-yet-classified/riesz-integral/resolvent-mul-resolvent.md): the bounded algebra identity is written with the opposite resolvent sign. It is a comparison, not an assertion about compact differences of resolvents of two partial operators.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=184), second edition, AMS Graduate Studies in Mathematics 157, §6.4, Lemma 6.21, (6.37)–(6.38) and proof, p. 172. See §2.4, (2.69)–(2.71), (2.84), pp. 83–85 for the convention, and [§4.2, Lemma 4.4, pp. 135–136](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=147) for the meaning of the function space and the approximation step. The complex separable Hilbert-space convention is on p. 66.
- Pinned Physlib, [first resolvent identity on partial-operator domains](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L852-L872). Pinned Mathlib, [compactness after composition with a bounded linear operator on either side](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L271-L290), [norm-limit closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L459-L466) and [continuous functions vanishing at infinity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/ZeroAtInfty.lean#L42-L50).
