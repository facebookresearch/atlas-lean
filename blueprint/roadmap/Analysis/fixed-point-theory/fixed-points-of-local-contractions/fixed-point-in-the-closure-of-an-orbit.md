# Fixed point in the closure of an orbit

Let $D = (d_j)_{j\in J}$ be a family of semidistances on a set $F$ that is $\sigma$-Hausdorff and sequentially $\sigma$-complete, in the sense of
[local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md). Let $r : J \to J$, and let $T : F \to F$ be locally
Lipschitz with respect to $(D, r)$, with coefficients $\beta_j \ge 0$, as in the [fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md).
Suppose some $f \in F$ makes the series

$$\sum_{n\ge0}\beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}\,d_{r^{n+1}(j)}(f, Tf)$$

converge for every $j \in J$. Let $A$ be the $\sigma$-closure of the orbit $O(f) = \{T^nf : n \in \mathbb{N}\}$. Then $T$ has exactly one fixed point in $A$.

## Depends on

- [Local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md)
- [Fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md)

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Appendix, condition (A.1), Claim A.1, Corollary A.1 and Remark A.1 (printed pp.1139–1140).
