# Worked capstone: exact balancing of the tropical plane line

The three rays of $\operatorname{trop}(V(x + y + 1))$ emanate from $(0, 0)$ along primitive lattice directions $(-1, -1)$, $(0, 1)$, and $(1, 0)$ with unit weights, satisfying the exact balancing identity $(-1, -1) + (0, 1) + (1, 0) = (0, 0)$.

On the 1-dimensional tropical hypersurface $\operatorname{trop}(V(x + y + 1)) = R_1 \cup R_2 \cup R_3 \subset \mathbb{R}^2$ with unique vertex $\tau = \{(0, 0)\}$ (so $N_\tau = \{0\}$ and $N / N_\tau = \mathbb{Z}^2$):

1. Along $R_1 = \{(-t, -t) : t \ge 0\}$, the primitive outgoing lattice direction is $v_1 = (-1, -1)$ ($\gcd(|{-1}|, |{-1}|) = 1$) with weight $m(R_1) = 1$.
2. Along $R_2 = \{(0, t) : t \ge 0\}$, the primitive outgoing lattice direction is $v_2 = (0, 1)$ with weight $m(R_2) = 1$.
3. Along $R_3 = \{(t, 0) : t \ge 0\}$, the primitive outgoing lattice direction is $v_3 = (1, 0)$ with weight $m(R_3) = 1$.

The weighted sum of primitive outgoing directions at $(0, 0)$ vanishes identically in $\mathbb{Z}^2$:

$$m(R_1) v_1 + m(R_2) v_2 + m(R_3) v_3 = 1 \cdot (-1, -1) + 1 \cdot (0, 1) + 1 \cdot (1, 0) = (0, 0).$$

Geometrically, each $v_i$ is the inward primitive normal to the corresponding edge of the standard triangle $\operatorname{conv}\{(0, 0), (1, 0), (0, 1)\}$, so balancing is equivalent to the closed perimeter identity of the dual Newton polygon.

## Depends on

- [Weighted balanced polyhedral complex](weighted-balanced-polyhedral-complex.md)
- [Worked capstone: tropicalization of the plane line $x + y + 1 = 0$](plane-line-tropicalization-capstone.md)

## Proof depends on

- [Weighted balanced polyhedral complex](weighted-balanced-polyhedral-complex.md)
- [Structure theorem and balancing condition for tropical varieties](structure-theorem-and-balancing-for-tropical-varieties.md)
- [Worked capstone: tropicalization of the plane line $x + y + 1 = 0$](plane-line-tropicalization-capstone.md)

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 1.3 (pp. 12–14) and Section 3.3 (Example 3.3.2, p. 111).
