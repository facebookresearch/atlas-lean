# Composition in source-law sum coordinates

Fix a prime $p$ and a commutative $\mathbb Z_{(p)}$-algebra $R$. Let
$f_1:F\to G$ and $f_2:G\to H$ be strict isomorphisms of $p$-typical
formal group laws with

$$f_1^{-1}(x)=\sum_{i\geq0}^{F}a_ix^{p^i},\qquad
f_2^{-1}(x)=\sum_{j\geq0}^{G}b_jx^{p^j},\qquad a_0=b_0=1.$$

Then the inverse of $f_2\circ f_1$ is

$$\sum_{i,j\geq0}^{F}a_i b_j^{p^i}x^{p^{i+j}}.$$

Consequently, for maps $\rho_1,\rho_2:A\to R$ satisfying
$\rho_1\eta_R=\rho_2\eta_L$, the composite’s coordinates are the unique
source-law sum coordinates of the displayed double $F$-sum. Grouping
the summands of each degree as an ordinary sum does not in general compute
those coordinates. This rule, for every $R$ and every such compatible pair of maps, uniquely
specifies the represented cooperation composition. All sums above are
formal series in $x$.

## Proof sketch

Ordinary composition gives $(f_2\circ f_1)^{-1}=f_1^{-1}\circ f_2^{-1}$.
Because $f_1^{-1}$ is a homomorphism from $G$ to $F$, it changes the
$G$-sum for $f_2^{-1}$ into the $F$-sum of its values on each term.
Substitute $b_jx^{p^j}$ into the source-law expansion of $f_1^{-1}$.
This gives the displayed double $F$-sum. Each coefficient involves
finitely many pairs $(i,j)$.

The represented pairs have the same middle law exactly when
$\rho_1\eta_R=\rho_2\eta_L$. Uniqueness of source-law sum coordinates
and the universal matched-pair property determine their composite
coefficient map. No formal-series evaluation at $x=1$ is required.

## Depends on

- [A strict matched pair of p-typical formal groups](p-typical-strict-matched-pair.md)
- [The universal strict matched-pair coefficient ring](universal-p-typical-strict-matched-pair.md)

## Proof depends on

- [The formal-group sum coordinates of an invertible series](formal-group-adic-sum-expansion.md)
- [The source-law criterion for a p-typical coordinate change](p-typical-coordinate-characterization.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Theorem A2.1.27(e) and its formal-x composition proof, p. 351.
