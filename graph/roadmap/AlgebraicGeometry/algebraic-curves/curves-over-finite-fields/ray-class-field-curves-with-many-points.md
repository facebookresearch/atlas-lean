# Ray class field constructions of curves over finite fields with many rational points

Global class field theory over a function field $K/\mathbb{F}_q$ constructs abelian extensions $L/K$ of controlled genus in which a prescribed nonempty set $S$ of rational places splits completely, yielding lower bounds on $N_q(g)$.

Let $K$ be a global function field with full constant field $\mathbb{F}_q$ and genus $g_K$, let $S$ be a nonempty finite set of degree-one places of $K$, and let $\mathfrak{m} = \sum_{P} n_P P$ be an effective divisor of $K$ supported away from $S$. Let $K_S^{\mathfrak{m}}$ denote the maximal abelian extension of $K$ of conductor dividing $\mathfrak{m}$ in which every place in $S$ splits completely (the **ray class field** of conductor $\mathfrak{m}$ with splitting set $S$).

Then $K_S^{\mathfrak{m}}/K$ is a finite abelian extension with full constant field $\mathbb{F}_q$ whose Galois group is canonically isomorphic via the Artin reciprocity map to the ray class group $\mathrm{Cl}_S^{\mathfrak{m}}(K)$. For any intermediate extension $K \subseteq L \subseteq K_S^{\mathfrak{m}}$ of degree $d = [L : K]$:

1. Every place in $S$ splits completely in $L$, giving the lower bound $N(L) \ge d\, |S|$.
2. The genus $g(L)$ is determined from the conductors $\mathfrak{f}(\chi)$ of the characters $\chi \in \widehat{\mathrm{Gal}(L/K)}$ via the **conductor–discriminant formula** and Riemann–Hurwitz:

$$
2g(L) - 2 = d(2g_K - 2) + \sum_{\chi \in \widehat{\mathrm{Gal}(L/K)}} \deg \mathfrak{f}(\chi).
$$

Selecting narrow ray class quotients maximizes the ratio $N(L)/g(L)$ and yields explicit record-setting lower bounds on $N_q(g)$.

## Depends on

- [Weil zeta function and L-polynomial of a curve over a finite field](zeta-function-of-a-curve-over-a-finite-field.md)
- [Genus of a smooth proper curve](../jacobians-of-curves/genus.md)

## Proof depends on

- [Weil zeta function and L-polynomial of a curve over a finite field](zeta-function-of-a-curve-over-a-finite-field.md)

## Expansion

Break down into: (1) definition of the ray class group $\mathrm{Cl}_S^{\mathfrak{m}}(K)$ via ideles of a global function field; (2) global Artin reciprocity and finiteness of $[K_S^{\mathfrak{m}}:K]$ when $S \neq \emptyset$; (3) Artin conductor–discriminant formula for abelian extensions of function fields and application of Riemann–Hurwitz.

## Sources

- H. Niederreiter and C. Xing, *Rational Points on Curves over Finite Fields: Theory and Applications*, London Mathematical Society Lecture Note Series 285, Cambridge University Press, 2001, [doi:10.1017/CBO9780511546778](https://doi.org/10.1017/CBO9780511546778), Chapter 3, Theorems 3.4.3 and 3.4.6.
- K. E. Lauter, "Ray class field constructions of curves over finite fields with many rational points", in *Algorithmic Number Theory (ANTS II)*, Lecture Notes in Computer Science 1122, Springer, 1996, pp. 187–195, [doi:10.1007/3-540-61581-4_54](https://doi.org/10.1007/3-540-61581-4_54).
