# Worked capstone: exact slice genus and chirality of the right-handed trefoil

Combining $s(T_{2,3}) = 2$ with Rasmussen's slice-genus bound and the genus-$1$ Seifert surface proves $g_4(T_{2,3}) = g_3(T_{2,3}) = 1$, establishing that the right-handed trefoil is neither smoothly slice nor amphichiral.

**Theorem.** For the right-handed trefoil $T_{2,3}$:

1. **Lower bound:** By Rasmussen's slice-genus bound and $s(T_{2,3}) = 2$,

$$
g_4(T_{2,3}) \ge \frac{|s(T_{2,3})|}{2} = \frac{2}{2} = 1.
$$

2. **Matching upper bound:** Seifert's algorithm on the $3$-crossing diagram $D$ ($c(D) = 3$ crossings, $O(D) = 2$ Seifert circles) constructs an explicit smooth oriented Seifert surface $F_D \subset S^3$ with $\chi(F_D) = 2 - 3 = -1$ and genus $g(F_D) = (1 - (-1))/2 = 1$. Hence $g_4(T_{2,3}) \le g_3(T_{2,3}) \le 1$, pinning down

$$
g_4(T_{2,3}) = g_3(T_{2,3}) = 1.
$$

3. **Non-sliceness and chirality:** In particular, $T_{2,3}$ is not smoothly slice ($g_4(T_{2,3}) = 1 > 0$), and by mirror symmetry its mirror image (the left-handed trefoil $\overline{T_{2,3}}$) satisfies $s(\overline{T_{2,3}}) = -2 \ne 2 = s(T_{2,3})$, providing a categorified witness of chirality.

## Depends on

- [Worked capstone: Lee spectral sequence and Rasmussen s-invariant of the right-handed trefoil](trefoil-lee-spectral-sequence-and-s-invariant.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)
- [Existence of a chiral knot](../exists-chiral-knot.md)

## Proof depends on

- [Worked capstone: Lee spectral sequence and Rasmussen s-invariant of the right-handed trefoil](trefoil-lee-spectral-sequence-and-s-invariant.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](seifert-surface-and-three-genus.md)
- [Mirror symmetry of Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-mirror-symmetry.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Theorem 1 and Section 5.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
