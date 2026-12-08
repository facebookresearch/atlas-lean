# Finite equation lifting through pure embeddings

Let $i:A\to B$ be universally injective over a commutative unital ring $R$.
Let $a_{kj}\in R$ be a finite $n$-by-$m$ matrix, and let $x_k\in A$ and
$y_j\in B$ satisfy $i(x_k)=\sum_j a_{kj}y_j$ for all $k$. There are
$z_j\in A$ with $x_k=\sum_j a_{kj}z_j$ for all $k$. Either rank may be zero.

## Proof sketch

Let $d:R^m\to R^n$ be the matrix map and $Q=\operatorname{coker}d$.
For any module $X$, the map $R^n\otimes_R X\to X^n$ sends $r\otimes x$ to
$(r_kx)_k$ and has inverse $(x_k)_k\mapsto\sum_k e_k\otimes x_k$.
The composites are identities by the basis expansion and the tensor
relations. Under these coordinates $d\otimes 1_X$ is the matrix on tuples
with entries in $X$, also for $n=0$ or $m=0$.
By right exactness, the class of $(x_k)_k$ in $Q\otimes_R A$ vanishes iff
it is in the image of that matrix over $A$. Its image in $Q\otimes_R B$
vanishes by the equations over $B$. Tensor symmetry and universal
injectivity of $i$ make $Q\otimes_R A\to Q\otimes_R B$ injective, so its
original class vanishes. Reading off a matrix preimage gives the $z_j$.

## Sources

- [The Stacks Project, Algebra, finite-equation criterion and its proof](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L19651-L19725)
- [Mathlib, tensor coordinates for a basis in the left factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L128-L167)

## Depends on

- [Universally injective ordinary module maps](universally-injective-ordinary-module-maps.md)

## Proof depends on

- [Tensoring on the right preserves a right-exact pair](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/tensor-preserves-right-exact-pairs.md)
