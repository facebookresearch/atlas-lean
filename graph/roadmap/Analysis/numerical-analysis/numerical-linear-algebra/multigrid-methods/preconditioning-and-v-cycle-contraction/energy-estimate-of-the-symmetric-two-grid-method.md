# Energy estimate of the symmetric two-grid method

Under the smoother assumptions of the improved smoothing property and an approximation property of the energy projection onto the coarse space, the energy of the symmetric two-grid error is bounded by $c_a c_s / (2m)$ times the squared energy norm lost in $m$ smoothing steps.

Let $V$, $(\cdot, \cdot)$, $\|\cdot\|$, $A$, $\rho_A$, $(\cdot, \cdot)_A$, $\|\cdot\|_A$, $R$ and $S = I - RA$ be as on [Improved smoothing property of a symmetric smoother](improved-smoothing-property-of-a-symmetric-smoother.md), and assume its two conditions, $(Av, v) \le (R^{-1} v, v)$ and $(R^{-1} v, v) \le c_s \rho_A (v, v)$ for all $v \in V$. Let $V_H \subset V$ be a subspace, let $P_H : V \to V_H$ be the orthogonal projection for $(\cdot, \cdot)_A$, and assume the approximation property: there is a constant $c_a > 0$ such that

$$
\|u - P_H u\|_A^2 \le \frac{c_a}{\rho_A} \|Au\|^2 \qquad \text{for all } u \in V.
$$

For an integer $m \ge 1$, let $E^{\mathrm{TG}} = S^m (I - P_H) S^m$ be the error operator of the symmetric two-grid method with exact coarse solve. Then for all $u \in V$,

$$
(E^{\mathrm{TG}} u, u)_A = \|(I - P_H) S^m u\|_A^2 \le \frac{c_a c_s}{2m} \bigl((I - S^{2m}) u, u\bigr)_A .
$$

## Depends on

- [Improved smoothing property of a symmetric smoother](improved-smoothing-property-of-a-symmetric-smoother.md)

## Proof depends on

- [Improved smoothing property of a symmetric smoother](improved-smoothing-property-of-a-symmetric-smoother.md)

## Related topics

- [Mesh-independent two-grid multigrid contraction theorem](two-grid-mesh-independent-contraction.md): two-grid contraction under Hackbusch's smoothing and approximation properties.

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §2.3, the norm $\|u\|_{A^2} = \|Au\|$ in which the approximation property is written, p. 6; §5.1, Lemma 5.3 (inequality (30)) and its proof, pp. 13–14. The notes print the first assumption of Lemma 5.3 as $(Au, v) \le (R^{-1} u, u)$; it is assumption (R) of §3.2, $(Au, u) \le (R^{-1} u, u)$, as stated above. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
