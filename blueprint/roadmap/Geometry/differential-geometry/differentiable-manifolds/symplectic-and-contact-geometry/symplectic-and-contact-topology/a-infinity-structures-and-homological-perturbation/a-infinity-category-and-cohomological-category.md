# $A_\infty$-categories and the cohomological category

An $A_\infty$-category is the multi-object generalization of an $A_\infty$-algebra, with morphism complexes between every ordered pair of objects and higher compositions satisfying the Stasheff relations; when cohomologically unital, its cohomology forms an ordinary graded linear category.

Let $R$ be a commutative ring with identity.

1. **$A_\infty$-category:** A (non-unital) **$A_\infty$-category** $\mathcal A$ over $R$ consists of a set (or class) of objects $\operatorname{Ob}(\mathcal A)$, a $\mathbb Z$-graded (or $\mathbb Z/2$-graded) $R$-module $\hom_{\mathcal A}(X_0, X_1)$ for every pair $X_0, X_1 \in \operatorname{Ob}(\mathcal A)$, and for every integer $d \ge 1$ and every $(d + 1)$-tuple of objects $(X_0, \dots, X_d)$ an $R$-multilinear composition map of degree $2 - d$,

$$
\mu^d : \hom_{\mathcal A}(X_{d-1}, X_d) \otimes_R \cdots \otimes_R \hom_{\mathcal A}(X_0, X_1) \to \hom_{\mathcal A}(X_0, X_d)[2 - d],
$$

satisfying for every $d \ge 1$ and all homogeneous composable morphisms $a_k \in \hom_{\mathcal A}(X_{k-1}, X_k)$ ($1 \le k \le d$) the Stasheff $A_\infty$-relations

$$
\sum_{m=1}^{d} \sum_{n=0}^{d-m} (-1)^{\maltese_n} \mu^{d-m+1}\bigl(a_d, \dots, a_{n+m+1}, \mu^m(a_{n+m}, \dots, a_{n+1}), a_n, \dots, a_1\bigr) = 0,
$$

with $\maltese_n = \sum_{j=1}^n (|a_j| - 1)$. An $A_\infty$-category with one object is an $A_\infty$-algebra.

2. **Cohomological category $H(\mathcal A)$ and degree-$0$ category $H^0(\mathcal A)$:** Since $(\mu^1)^2 = 0$, each $\hom_{\mathcal A}(X_0, X_1)$ is a cochain complex with cohomology $H^*(\hom_{\mathcal A}(X_0, X_1))$. By the $d = 2$ and $d = 3$ relations, the induced binary product

$$
[a_2] \cdot [a_1] = (-1)^{|a_1|} [\mu^2(a_2, a_1)]
$$

is well defined and strictly associative. When $\mathcal A$ is **cohomologically unital**—meaning every object $X$ admits a class $[e_X] \in H^0(\hom_{\mathcal A}(X, X))$ acting as a two-sided identity for $\cdot$—the cohomology $H(\mathcal A)$ is an ordinary graded $R$-linear category, and its degree-$0$ part $H^0(\mathcal A)$ is an ordinary $R$-linear category.

## Depends on

- [$A_\infty$-algebras and the Stasheff quadratic relations](a-infinity-algebra-and-stasheff-relations.md)

## Proof depends on

- [$A_\infty$-algebras and the Stasheff quadratic relations](a-infinity-algebra-and-stasheff-relations.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1a and §2a ($A_\infty$-categories and cohomological unitality), [doi:10.4171/063](https://doi.org/10.4171/063).
- M. Kontsevich and Y. Soibelman, *Notes on $A_\infty$-algebras, $A_\infty$-categories and non-commutative geometry*, Lecture Notes in Physics 757, Springer, 2009, §4.2, [doi:10.1007/978-3-540-68030-7_6](https://doi.org/10.1007/978-3-540-68030-7_6).
