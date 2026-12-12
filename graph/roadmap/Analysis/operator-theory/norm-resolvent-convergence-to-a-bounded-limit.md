# Norm-resolvent convergence to a bounded operator forces eventual norm convergence

Let $A_n$ be self-adjoint operators on a separable complex Hilbert space $H$, with possibly proper domains, and let $A$ be bounded and self-adjoint on all of $H$. For $T=A$ or $A_n$ put $R_T=(T-iI)^{-1}:H\to H$. If

$$\|R_{A_n}-R_A\|\longrightarrow0,$$

then there is $N$ such that for every $n\ge N$ one has $D(A_n)=H$ and $A_n$ is bounded. On this tail, $\|A_n-A\|\to0$ in operator norm.

## Depends on

- [Densely defined Hilbert operators and their adjoints](spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the domain is part of an operator; the range of $R_T$ is precisely $D(T)$.
- [Bounded linear operator between normed spaces, and its operator norm](bounded-operators/bounded-linear-operator.md): use the operator norm for bounded maps on the common Hilbert space.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](spectral-theory/separable-unbounded-spectral-multiplication.md): in the model $UTU^{-1}=$ multiplication by a real $f$ on its maximal domain, $(f-i)^{-1}$ is a bounded multiplier and maps $L^2$ onto $\{g: fg\in L^2\}$. Hence $R_T$ is bounded on $H$, inverts $T-iI$, and has range exactly $D(T)$.
- [Self-adjoint operator minus $i$ is invertible](spectral-theory/cayley-transform/is-unit-sub-i-smul-one-of-is-self-adjoin.md): for bounded $A$, $R_A$ is invertible in the algebra of bounded operators with inverse $A-iI$. This conclusion about the inverse is not assumed for $A_n$.
- [Small perturbations of an invertible element stay invertible](../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/condition-number-bound/is-unit-sub.md): let $M=\|A-iI\|$ and $d_n=\|R_{A_n}-R_A\|$. Eventually $Md_n<1$, so the small perturbation $R_{A_n}$ of $R_A$ is invertible as a bounded operator on $H$. In particular it is onto, so $D(A_n)=H$ and $A_n=R_{A_n}^{-1}+iI$ is bounded.
- [Change of the inverse](../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/condition-number-bound/norm-inverse-sub-sub-le.md): the inverse perturbation bound gives $\|A_n-A\|=\|R_{A_n}^{-1}-R_A^{-1}\|\le M^2d_n/(1-Md_n)\to0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=195), AMS Graduate Studies in Mathematics 157 (2014), §6.6. The eventual boundedness and operator-norm convergence are posed as an exercise in Problem 6.19, p. 183. Definition (6.49), p. 179, and Corollary 6.32, p. 180, allow the norm-resolvent test at $i$. The proof above applies the bounded inverse perturbation estimate directly to the resolvents.
