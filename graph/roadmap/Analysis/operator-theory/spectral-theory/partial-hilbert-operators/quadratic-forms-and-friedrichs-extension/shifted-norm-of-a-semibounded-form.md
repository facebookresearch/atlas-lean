# Shifted norm of a semibounded Hermitian form

Let $V$ be a dense linear subspace of a separable complex Hilbert space $H$, with inner product linear in the second variable. A sesquilinear form $s:V\times V\to\mathbb C$ is conjugate-linear in its first variable and linear in its second. Its quadratic form is the diagonal $q(u)=s(u,u)$. The form is Hermitian when $s(v,u)=\overline{s(u,v)}$ for $u,v\in V$. A Hermitian form is semibounded from below if some $m\in\mathbb R$ satisfies $q(u)\ge m\|u\|_H^2$ throughout $V$; it is nonnegative if $m=0$ is a lower bound.

For a chosen lower bound $m$, the shifted inner product and form norm on $V$ are

$$
(u,v)_{q,m}=s(u,v)+(1-m)\langle u,v\rangle_H,\qquad
\|u\|_{q,m}=\sqrt{q(u)+(1-m)\|u\|_H^2}.
$$

Write $H_{q,m}$ for the completion of $V$ in this norm: its elements are form-norm Cauchy sequences, identified when the form norm of their difference tends to zero.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.3, p. 80, definitions following Theorem 2.13; §0.3, (0.36), p. 21 (sesquilinearity); §0.4, p. 26 (completion); §1.2, p. 48 (standing separability convention).
