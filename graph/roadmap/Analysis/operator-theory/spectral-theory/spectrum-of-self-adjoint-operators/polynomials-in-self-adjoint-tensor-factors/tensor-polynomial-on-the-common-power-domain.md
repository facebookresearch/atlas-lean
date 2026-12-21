# Tensor polynomial on the common power domain

Let $A_j$ be self-adjoint on a separable complex Hilbert space $H_j$ for $1\le j\le n$, with $n\ge1$. Work in the completed Hilbert tensor product of the $H_j$: on pure tensors the inner product is the product of the factor inner products. Let $P(x)=\sum_\alpha c_\alpha x_1^{\alpha_1}\cdots x_n^{\alpha_n}$ be a real polynomial, with finitely many nonzero coefficients. Put $N=\deg P$ for $P\ne0$ and take $N=0$ for the zero polynomial. Use $A_j^0=I$ and take powers by composition on their actual domains.

The initial domain $\mathcal D_N$ consists of finite linear combinations of tensors $u_1\otimes\cdots\otimes u_n$ with $u_j\in D(A_j^N)$ for every $j$. On that span the tensor polynomial $T_P$ is defined by linear extension of

$$T_P(u_1\otimes\cdots\otimes u_n)=\sum_\alpha c_\alpha\,(A_1^{\alpha_1}u_1)\otimes\cdots\otimes(A_n^{\alpha_n}u_n).$$

Each power acts in its own factor; the notation is not evaluation on a collection of arbitrary operators on a common space.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Related topics

- [Completed Tensor Product](../../../../hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md): tensor product bases in the Hilbert completion.
- [Pure tensor formula for a completed operator tensor](../../../../hilbert-spaces/hilbert-tensor-products/map-lcompletion-tmul.md): the two-factor action for bounded maps.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=155), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.4, (1.37)–(1.41) and completion, pp. 52–53; §4.6, (4.50)–(4.52), p. 143; separability convention after Theorem 1.5, p. 48.
