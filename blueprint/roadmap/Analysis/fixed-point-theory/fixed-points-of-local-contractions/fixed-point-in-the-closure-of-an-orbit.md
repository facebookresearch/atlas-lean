# Fixed point in the closure of an orbit

Let $D = (d_j)_{j\in J}$ be a family of semidistances on a set $F$ that is $\sigma$-Hausdorff and sequentially $\sigma$-complete, in the sense of
[local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md). Let $r : J \to J$, and let $T : F \to F$ be locally
Lipschitz with respect to $(D, r)$, with coefficients $\beta_j \ge 0$, as in the [fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md).
Suppose some $f \in F$ makes the series

$$\sum_{n\ge0}\beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}\,d_{r^{n+1}(j)}(f, Tf)$$

converge for every $j \in J$. Let $A$ be the $\sigma$-closure of the orbit $O(f) = \{T^nf : n \in \mathbb{N}\}$. Then $T$ has exactly one fixed point in $A$.

*Proof.* We check the hypotheses of the fixed-point theorem for $A$.

*Invariance and completeness.* $T$ is $\sigma$-continuous, since $d_j(Tg, Th) \le \beta_jd_{r(j)}(g, h)$. As $T(O(f)) \subseteq O(f)$, continuity gives $T(A) \subseteq A$. A $\sigma$-Cauchy
sequence in $A$ converges in $F$, because $F$ is sequentially complete. Its limit lies in $A$, because $A$ is closed. $A$ is nonempty.

*Boundedness.* Each $d_j$ is $\sigma$-continuous, so

$$\operatorname{diam}_j(A) = \operatorname{diam}_j(O(f)) \le 2\sup_nd_j(T^nf, f) .$$

By the triangle inequality and the Lipschitz bound applied $k$ times,

$$d_j(T^{n+1}f, f) \le \sum_{k=0}^nd_j(T^{k+1}f, T^kf) \le d_j(Tf, f) + \sum_{k\ge1}\beta_j\cdots\beta_{r^{k-1}(j)}\,d_{r^k(j)}(Tf, f) .$$

Write $S_j$ for the right-hand side, which is finite by hypothesis. Then $\operatorname{diam}_j(A) \le 2S_j$.

*The existence condition.* Write $\Pi_n = \beta_j\beta_{r(j)}\cdots\beta_{r^n(j)}$. Applying the bound with $r^{n+1}(j)$ in place of $j$,

$$\Pi_n\operatorname{diam}_{r^{n+1}(j)}(A) \le 2\sum_{m\ge n}\beta_j\cdots\beta_{r^m(j)}\,d_{r^{m+1}(j)}(f, Tf) .$$

The right-hand side is twice a tail of the convergent series, so it tends to $0$. The fixed-point theorem now gives a fixed point in $A$, unique in $A$. $\square$

The source states this as its Corollary A.1, proved through its Claim A.1, and notes in Remark A.1 that it removes the locally convex vector-space
assumption of Hadžić. The proof is this page's own write-up of the source's argument.

## Depends on

- [Local contraction with respect to a family of semidistances](local-contraction-with-respect-to-a-family-of-semidistances.md)
- [Fixed-point theorem for local contractions](fixed-point-theorem-for-local-contractions.md)

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Appendix, condition (A.1), Claim A.1, Corollary A.1 and Remark A.1 (printed pp.1139–1140).
