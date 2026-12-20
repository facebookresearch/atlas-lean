# Diagonal form of a semisimple CohFT at framed marks

Let $\Omega$ be a complex CohFT with flat unit and finite-dimensional semisimple Frobenius algebra $(A,\eta,\bullet,\mathbf 1)$. Write $P_1,\ldots,P_N$ for its primitive idempotents. For each $i$ choose a square root $s_i$ of $\eta(P_i,P_i)\ne 0$ and set $p_i=P_i/s_i$.

For $g\ge 0$, $n\ge 1$ and $2g-2+n>0$, let $q:\widetilde{\mathcal M}_{g,n}\to\overline{\mathcal M}_{g,n}$ forget the tangent rays at all $n$ ordered marks of a smooth curve. On this space use the pullbacks $q^*\kappa_j$ of the pointed classes $\kappa_j=\pi_*(\psi_{n+1}^{j+1})$, where $\pi$ forgets the last mark.

There are constants $a_{ij}\in\mathbb C$ for $1\le i\le N$ and $j\ge 1$, independent of $g,n$, such that

$$
q^*\Omega_{g,n}(p_{i_1},\ldots,p_{i_n})=
\begin{cases}
s_i^{2-2g-n}\exp\!\left(\sum_{j\ge 1}a_{ij}\,q^*\kappa_j\right)
 & i_1=\cdots=i_n=i,\\
0 & \text{otherwise}.
\end{cases}
$$

The exponential is taken in cohomology, with only finitely many terms contributing in each degree. The formula concerns the pullback with at least one framed mark, not a value on an unmarked surface.

## Depends on

- [CohFT axioms and flat unit](cohomological-field-theory-axioms.md)
- [Normalized idempotents of a semisimple topological field theory](topological-field-theory-and-semisimple-classification.md)
- [Tangent rays at marked points](homological-stability-for-framed-marks.md)
- [Pointed $\kappa$-classes](../tautological-ring/kappa-classes-on-mbar-gn.md)

## Proof depends on

- [Group-like classes for stable surface sewing](group-like-classes-for-stable-sewing.md)
- [Homological stability for surfaces with framed marks](homological-stability-for-framed-marks.md)
- [The handle element and the topological field theory in the idempotent basis](topological-field-theory-and-semisimple-classification.md)

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), [arXiv:0712.0160v3](https://arxiv.org/abs/0712.0160v3), §§0.3–0.4, 1.3(i), 2.1–2.5, 3.1 and 3.16, Proposition 3.3 and Remark 3.4, pp. 2–3, 5, 12–13, 17 and 19.
