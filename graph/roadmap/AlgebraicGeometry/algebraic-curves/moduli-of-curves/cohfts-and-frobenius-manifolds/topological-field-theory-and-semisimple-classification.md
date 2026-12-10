# Classification of 2D topological field theories and semisimple degree-$0$ CohFTs

A degree-$0$ CohFT (2D topological field theory) with flat unit is equivalent to a finite-dimensional commutative unital Frobenius algebra $(V, \eta, \bullet, \mathbf{1})$, and when $(V, \bullet)$ is semisimple over $\mathbb{C}$ its values in all genera are diagonal in the normalized idempotent basis.

Let $\omega_{g,n} \colon V^{\otimes n} \to H^0(\overline{\mathcal{M}}_{g,n}, \mathbb{C}) \cong \mathbb{C}$ be a topological field theory (the degree-$0$ truncation of a CohFT $\Omega$ with flat unit $\mathbf{1}$).

1. **Bijection with Frobenius algebras**: $\omega_{0,3}$ and $\eta$ define a commutative, associative, unital Frobenius algebra product $u \bullet v$ on $V$, and conversely the splitting axioms uniquely determine $\omega_{g,n}$ for every $2g - 2 + n > 0$ from $(V, \eta, \bullet, \mathbf{1})$ via the handle-attaching element $H := \sum_{\alpha,\beta} \eta^{\alpha\beta} e_\alpha \bullet e_\beta$:

$$\omega_{g,n}(v_1, \dots, v_n) = \eta\!\left(v_1 \bullet \cdots \bullet v_n \bullet H^g, \mathbf{1}\right);$$

2. **Semisimple diagonalization**: if $(V, \bullet)$ is semisimple over $\mathbb{C}$ with orthogonal idempotents $e_1, \dots, e_N$ ($e_i \bullet e_j = \delta_{ij} e_i$, $\mathbf{1} = \sum_{i=1}^N e_i$) and nonzero diagonal norms $\eta(e_i, e_j) = \delta_{ij} \Delta_i^{-1}$ (with $\Delta_i \in \mathbb{C}^\times$), then the normalized basis $\tilde{e}_i := \sqrt{\Delta_i}\, e_i$ is orthonormal ($\eta(\tilde{e}_i, \tilde{e}_j) = \delta_{ij}$), $H = \sum_{i=1}^N \Delta_i e_i$, and

$$\omega_{g,n}(e_{i_1}, \dots, e_{i_n}) = \delta_{i_1 = \dots = i_n} \Delta_{i_1}^{g - 1}, \qquad \omega_{g,n}(\tilde{e}_{i_1}, \dots, \tilde{e}_{i_n}) = \delta_{i_1 = \dots = i_n} \Delta_{i_1}^{g - 1 + n/2}.$$

## Depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Frobenius algebras and WDVV associativity equations from CohFTs](wdvv-associativity-equations-from-cohfts.md)

## Proof depends on

- [Kontsevich–Manin axioms for a cohomological field theory (CohFT)](cohomological-field-theory-axioms.md)
- [Frobenius algebras and WDVV associativity equations from CohFTs](wdvv-associativity-equations-from-cohfts.md)

## Sources

- L. Abrams, *Two-dimensional topological quantum field theories and Frobenius algebras*, J. Knot Theory Ramifications 5 (1996), Theorem 1, pp. 569–587, [https://doi.org/10.1142/S0218216596000333](https://doi.org/10.1142/S0218216596000333).
- J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, LMS Student Texts 59, Cambridge University Press, 2004, Chapter 2–3, pp. 99–165, [https://doi.org/10.1017/CBO9780511615443](https://doi.org/10.1017/CBO9780511615443).
- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), §1, pp. 525–532, [https://doi.org/10.1007/s00222-011-0352-5](https://doi.org/10.1007/s00222-011-0352-5).
