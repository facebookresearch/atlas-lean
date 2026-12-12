# Essential spectrum of a countable orthogonal sum can exceed the union

For each $n\ge1$ let $A_n$ be self-adjoint on a complex Hilbert space $H_n$. Let $A=\bigoplus_n A_n$ be their orthogonal sum on the Hilbert space of square-summable vectors $x=(x_n)$, with domain consisting of those $x$ for which $x_n\in D(A_n)$ for every $n$ and $\sum_n\|A_nx_n\|^2<\infty$. Then

$$\bigcup_{n\ge1}\sigma_{\rm ess}(A_n)\ \subseteq\ \sigma_{\rm ess}(A).$$

Here the essential spectrum is the spectrum with its isolated eigenvalues of finite multiplicity removed. The inclusion can be strict even when all the blocks are identical: for $H_n=\mathbb C$ and $A_n=I$ each essential spectrum is empty, whereas the essential spectrum of $A$ is $\{1\}$.

## Depends on

- [Hilbert direct sum of representations](../../../not-yet-classified/hilbert-direct-sum/hilbert-direct-sum.md): the underlying space is the Hilbert direct sum, so a single-block vector embeds isometrically, and $A$ acts on its stated domain by $(Ax)_n=A_nx_n$.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of adjoint domains; none of the blocks is assumed bounded.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): multiplicity here is the dimension of the space of vectors in the operator domain satisfying $A_nx=\lambda x$.

## Proof depends on

- [Resolvent set of a direct sum operator](resolvent-set-prod-map.md): the block inverse argument extends in one direction without a uniform hypothesis on the blocks: if $A-zI$ has bounded inverse $R$, the inverse for $A_n-zI$ is the compression $P_n R J_n$, with $J_n$ the coordinate inclusion and $P_n$ the coordinate projection. Indeed, projecting $(A-zI)R J_n y=J_ny$ proves a right inverse and applying $R$ to $(A-zI)J_nx=J_n(A_n-zI)x$ proves a left inverse on $D(A_n)$. The graph domain makes both identities valid. Thus $\sigma(A_n)\subseteq\sigma(A)$ for each $n$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): an isolated spectral point $\lambda$ of a self-adjoint operator is an eigenvalue: its spectral projection on $\{\lambda\}$ cannot vanish, since otherwise the function $1/(t-\lambda)$, set to zero at $\lambda$, is bounded on the rest of the spectrum and gives a bounded inverse there and hence on the whole space. The range of the singleton projection consists of eigenvectors. Now an accumulation point of a block spectrum remains an accumulation point of the full spectrum by inclusion. The other possibility for a block essential spectral point is an eigenvalue of infinite multiplicity; its one-block eigenvectors remain independent eigenvectors of $A$. Neither type can be an isolated eigenvalue of finite multiplicity of $A$.
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md): in the bounded example each block has the one isolated simple eigenvalue $1$. The sum is the identity on $\ell^2(\mathbb N)$: its only spectral point is $1$, now with an infinite-dimensional eigenspace. Equivalently its coordinate unit vectors are a weakly null sequence with zero residual at $1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=282), AMS Graduate Studies in Mathematics 157 (2014), §10.4, Problem 10.8, printed p. 270. Proving the essential-spectrum inclusion and giving a strict example are posed as an exercise in Problem 10.8. See §2.5, (2.98) and Theorem 2.24, (2.99)–(2.100), p. 89, for the orthogonal-sum domain and resolvent, and §6.4, (6.29)–(6.30), p. 170, for the discrete/essential distinction.
