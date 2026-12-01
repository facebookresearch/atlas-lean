# Local contraction with respect to a family of semidistances

Let $F$ be a set and $D = (d_j)_{j\in J}$ a family of semidistances on $F$ (symmetric, satisfying the triangle
inequality and vanishing on the diagonal, but possibly zero off it). The $\sigma$-topology is the weak topology
on $F$ defined by $D$. A sequence is *$\sigma$-Cauchy* if it is $d_j$-Cauchy for every $j$; a subset $A$ is
*sequentially $\sigma$-complete* if every $\sigma$-Cauchy sequence in $A$ converges in $A$ for $\sigma$; it is
*$\sigma$-bounded* if $\operatorname{diam}_j(A) = \sup\{d_j(f, g) : f, g \in A\}$ is finite for every $j$; and $F$ is
*$\sigma$-Hausdorff* if for all $f \ne g$ in $F$ some $d_j(f, g) > 0$.

Given a function $r : J \to J$, an operator $T : F \to F$ is a *local contraction with respect to $(D, r)$* if for
every $j \in J$ there is $\beta_j \in [0, 1)$ such that

$$d_j(Tf, Tg) \le \beta_j\, d_{r(j)}(f, g)\qquad\text{for all } f, g \in F.$$

When $r$ is the identity, $T$ is a *$0$-local contraction*.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. F. Martins-da-Rocha and Y. Vailakis, "Existence and uniqueness of a fixed point for local contractions", *Econometrica* 78(3):1127–1141, 2010, <https://doi.org/10.3982/ECTA7920>, Section 2: the definitions before Definition 2.1, Definition 2.1, footnote 6 and Remark 2.3.
