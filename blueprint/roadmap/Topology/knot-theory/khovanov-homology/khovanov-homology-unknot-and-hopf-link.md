# Khovanov homology of the unknot and positive Hopf link

The integral Khovanov homology of the unknot is free of rank $2$ in bidegrees $(0, -1)$ and $(0, 1)$, and that of the positive Hopf link $H_+$ is free of rank $4$ in bidegrees $(0, 0), (0, 2), (2, 4), (2, 6)$.

1. **Unknot $U$:** Representing $U$ by the $0$-crossing circle diagram gives $n_+ = n_- = 0$, $C^0(U; \mathbb{Z}) = A = \mathbb{Z}_{(0,1)} \oplus \mathbb{Z}_{(0,-1)}$, and $d = 0$, so

$$
\operatorname{Kh}^{i,j}(U; \mathbb{Z}) \cong \begin{cases} \mathbb{Z} & (i, j) \in \{(0, -1), (0, 1)\}, \\ 0 & \text{otherwise}, \end{cases}
$$

with $\chi_q(\operatorname{Kh}(U)) = q + q^{-1}$.
2. **Positive Hopf link $H_+$:** Representing $H_+$ as the closure of the $2$-strand positive braid $\sigma_1^2$ ($c = n_+ = 2$, $n_- = 0$, $w = +2$) gives $2^2 = 4$ states with circle counts $k(00) = 2$, $k(10) = k(01) = 1$, $k(11) = 2$. Computing the four graded pieces ($j \in \{0, 2, 4, 6\}$) shows zero torsion and exactly four free rank-$1$ generators:

$$
\operatorname{Kh}^{i,j}(H_+; \mathbb{Z}) \cong \begin{cases} \mathbb{Z} & (i, j) \in \{(0, 0), (0, 2), (2, 4), (2, 6)\}, \\ 0 & \text{otherwise}. \end{cases}
$$

Its graded Euler characteristic is $\chi_q(\operatorname{Kh}(H_+)) = 1 + q^2 + q^4 + q^6 = (q + q^{-1})(q + q^5)$, matching $V_{H_+}(t) = -t^{1/2} - t^{5/2}$ under $t^{1/2} = -q$.

## Depends on

- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](khovanov-decategorification-jones-polynomial.md)
- [Unlink](../knots-links-and-ambient-isotopy/unlink.md)
- [Hopf Link](../knots-links-and-ambient-isotopy/hopf-link.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Ambient-isotopy invariance of Khovanov homology](khovanov-homology-link-invariance.md)
- [Decategorification: graded Euler characteristic equals the unnormalized Jones polynomial](khovanov-decategorification-jones-polynomial.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 7.2, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.6, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
