# $A_\infty$-algebras and $A_\infty$-categories

An $A_\infty$-category generalizes differential graded categories by replacing strict associativity with an infinite hierarchy of higher multilinear compositions obeying the Stasheff quadratic relations, whose cohomology forms an ordinary graded category.

Let $R$ be a commutative ring (typically a field $\mathbb K$ or Novikov field $\Lambda$).

1. A (non-unital) **$A_\infty$-category** $\mathcal A$ over $R$ consists of a class of objects $\operatorname{Ob}(\mathcal A)$, a $\mathbb Z$-graded (or $\mathbb Z/2$-graded) $R$-module $\hom_{\mathcal A}(X_0, X_1)$ for every pair of objects, and $R$-multilinear composition maps of degree $2 - d$ for every integer $d \ge 1$,

    $$
    \mu^d : \hom_{\mathcal A}(X_{d-1}, X_d) \otimes_R \cdots \otimes_R \hom_{\mathcal A}(X_0, X_1) \to \hom_{\mathcal A}(X_0, X_d)[2 - d],
    $$

    satisfying for every $d \ge 1$ and homogeneous composable morphisms $a_d, \dots, a_1$ the **Stasheff $A_\infty$-relations**

    $$
    \sum_{m=1}^d \sum_{n=0}^{d-m} (-1)^{\maltese_n} \mu^{d-m+1}\bigl(a_d, \dots, a_{n+m+1}, \mu^m(a_{n+m}, \dots, a_{n+1}), a_n, \dots, a_1\bigr) = 0,
    $$

    where $\maltese_n = \sum_{j=1}^n (|a_j| - 1)$ is the shifted-degree sign. When $\operatorname{Ob}(\mathcal A)$ has one object, $\mathcal A$ is an **$A_\infty$-algebra**.

2. For $d = 1$, $\mu^1 \circ \mu^1 = 0$, so $(\hom_{\mathcal A}(X_0, X_1), \mu^1)$ is a cochain complex; $d = 2$ makes $\mu^2$ a chain map; $d = 3$ makes $\mu^2$ associative up to the homotopy $\mu^3$. Thus when $\mathcal A$ is **cohomologically unital** ($H^*(\hom_{\mathcal A}(X, X))$ has a unit for $\mu^2$), the cohomology $H(\mathcal A)$ with morphisms $H^*(\hom_{\mathcal A}(X_0, X_1))$ and composition $[a_2] \cdot [a_1] = (-1)^{|a_1|}[\mu^2(a_2, a_1)]$ is an ordinary associative graded category.

3. An **$A_\infty$-functor** $\mathcal F : \mathcal A \to \mathcal B$ consists of a map on objects and multilinear maps $\mathcal F^d$ ($d \ge 1$) of degree $1 - d$ intertwining the $\mu^k$; it is a **quasi-equivalence** if $H(\mathcal F) : H(\mathcal A) \to H(\mathcal B)$ is an equivalence of categories.

## Depends on

- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)

## Proof depends on

- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)

## Sources

- J. D. Stasheff, *Homotopy associativity of H-spaces, I*, Trans. Amer. Math. Soc. 108 (1963), 275–292, [doi:10.1090/S0002-9947-1963-0158400-5](https://doi.org/10.1090/S0002-9947-1963-0158400-5); *II*, Trans. Amer. Math. Soc. 108 (1963), 293–312, [doi:10.1090/S0002-9947-1963-0158401-7](https://doi.org/10.1090/S0002-9947-1963-0158401-7).
- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, [doi:10.4310/HHA.2001.v3.n1.a1](https://doi.org/10.4310/HHA.2001.v3.n1.a1).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/063](https://doi.org/10.4171/063), Chapter 1, §1a–1c ($A_\infty$-categories, $A_\infty$-functors, and cohomological categories).
