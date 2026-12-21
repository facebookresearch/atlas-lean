# The form completion of a nonnegative operator embeds in the Hilbert space

Let $T:D(T)\to H$ be a densely defined linear operator on a separable complex Hilbert space, with $\langle u,Tu\rangle\ge 0$ for $u\in D(T)$. Give $D(T)$ the inner product $(u,v)_T=\langle u,v\rangle+\langle u,Tv\rangle$, and let $V_T$ be its completion, with norm $\|\cdot\|_T$.

Taking the limit in $H$ of a sequence that is Cauchy for $\|\cdot\|_T$ defines an injective map $V_T\to H$ extending the inclusion of $D(T)$. The diagonal $u\mapsto\langle u,Tu\rangle$ is closable; its closure on the resulting subspace $V_T$ of $H$ is

$$
q_T(u)=\|u\|_T^2-\|u\|_H^2\qquad(u\in V_T).
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Shifted norm of a semibounded Hermitian form](shifted-norm-of-a-semibounded-form.md)
- [Closability and closure of a semibounded quadratic form](closure-of-a-semibounded-form.md)

## Proof depends on

- [Cauchy sequences under norm domination](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/cauchy-sequences-under-norm-domination.md)
- [A densely defined operator is symmetric exactly when its quadratic form is real](../../../symmetric-and-closed-unbounded-operators/symmetric-iff-real-quadratic-form.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [A two-term estimate for the shifted operator form norm](two-term-estimate-for-the-shifted-operator-form-norm.md)

## Expansion


The shifted form estimate separates the Cauchy difference from the term controlled by ambient convergence. Attach boundedness of a Cauchy sequence in its own norm to control the factor $\|u_n\|_T$ multiplying the Cauchy difference.

## Related topics

- [Positive operator on a real or complex inner product space](../../../bounded-operators/positive-operator-hilbert.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.3, (2.47)–(2.49), p. 77, and the paragraph on closability immediately before Theorem 2.14, p. 81; §1.2, p. 48 (standing separability convention).
