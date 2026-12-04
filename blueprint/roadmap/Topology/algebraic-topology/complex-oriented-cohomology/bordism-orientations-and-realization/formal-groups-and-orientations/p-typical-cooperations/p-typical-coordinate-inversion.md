# The source-law identity for reversed coordinates

Fix a prime $p$ and let $(F_L,f,F_R)$ be the universal strict matched
pair over $A$. Reversal is represented by a ring map $c:A\to A$.
It changes the source-law map to $\eta_R$ and the target-law map to
$\eta_L$. Its coordinate coefficients satisfy

$$x=\sum_{i,j\geq0}^{F_L}t_i c(t_j)^{p^i}x^{p^{i+j}}.$$

Here $t_0=c(t_0)=1$. The identity is an equality of formal series
over $A$, with addition performed using the source law $F_L$.

## Proof sketch

The reversed pair is $(F_R,f^{-1},F_L)$, so its representing map is
$c$ by the universal matched-pair property. Its inverse coordinate is
the original $f$, and the coordinate criterion writes
$f(x)=\sum_j^{F_R}c(t_j)x^{p^j}$. Apply $f^{-1}$ to this $F_R$-sum and
use its homomorphism identity. Substituting each term into
$f^{-1}(x)=\sum_i^{F_L}t_ix^{p^i}$ gives the displayed $F_L$-sum.
Since $f^{-1}(f(x))=x$, this is the required identity. Source and target
are interchanged because reversal interchanges those laws.

## Depends on

- [The universal strict matched-pair coefficient ring](universal-p-typical-strict-matched-pair.md)

## Proof depends on

- [The source-law criterion for a p-typical coordinate change](p-typical-coordinate-characterization.md)
- [Composition in source-law sum coordinates](p-typical-coordinate-composition.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Theorem A2.1.27(f) and its formal-x inverse-coordinate proof, pp. 351–352.
