# Fixed-point theorem for local contractions

Let $F$ be a set with a family $D = (d_j)_{j\in J}$ of semidistances such that $F$ is $\sigma$-Hausdorff, let
$r : J \to J$, and let $T : F \to F$ be *locally Lipschitz with respect to $(D, r)$*: for every $j \in J$ there is $\beta_j \ge 0$ with
$d_j(Tf, Tg) \le \beta_j\, d_{r(j)}(f, g)$ for all $f, g \in F$. (When every $\beta_j < 1$ this is a
[local contraction with respect to $(D, r)$](local-contraction-with-respect-to-a-family-of-semidistances.md); coefficients equal to $1$ are allowed here.) Let $A \subseteq F$ be nonempty, $\sigma$-bounded, sequentially $\sigma$-complete and
invariant, $T(A) \subseteq A$.

1. (Existence.) If for every $j \in J$

    $$\lim_{n\to\infty} \beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}\operatorname{diam}_{r^{n+1}(j)}(A) = 0,$$

    then $T$ has a fixed point $f^\star \in A$.

2. (Stability.) If moreover $h \in F$ satisfies, for every $j \in J$,

    $$\lim_{n\to\infty} \beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}\, d_{r^{n+1}(j)}(h, A) = 0,\qquad d_k(h, A) = \inf_{g \in A} d_k(h, g),$$

    then $T^n h$ converges to $f^\star$ in the $\sigma$-topology.

Every $h \in A$ satisfies the condition of part 2, so $f^\star$ is the unique fixed point in $A$; in fact it is the
unique fixed point in the set of all $h \in F$ satisfying that condition. Both parts need only $\beta_j \ge 0$.

## Depends on

- [Local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md)

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>:
    - Theorem 2.1, with footnote 7;
    - Remarks 2.2 and 2.5;
    - Appendix A (proof).
