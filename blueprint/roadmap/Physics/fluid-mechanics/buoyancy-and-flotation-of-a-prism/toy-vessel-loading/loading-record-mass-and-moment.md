# Total mass and first vertical moment of a loading record

A loading record lists a hull and the payloads it carries, each as a mass at a height. Folding the list from the hull outward keeps two running totals: the mass, and the first moment of mass about a datum plane.

Fix a datum plane in the rigid hull and a unit normal $\hat k$ pointing up when the hull is upright and level. A height is the signed distance along $\hat k$ from that plane; it is negative below the plane. Use a common length unit and a common mass unit for all entries.

A *loading record* $R=\big((M_h,z_h);\,[(m_1,z_1),\dots,(m_n,z_n)]\big)$ consists of a hull entry, a mass $M_h>0$ with a height $z_h\in\mathbb R$, and a finite list of $n\ge 0$ payload entries, masses $m_i\ge 0$ with heights $z_i\in\mathbb R$; the list may be empty. In the intended reading, $z_h$ is the height of the empty hull's center of mass and, when $m_i>0$, $z_i$ is the height of payload $i$'s center of mass; an entry with $m_i=0$ may record any height. The record's accumulators are the pairs $(M_k,S_k)$, $k=0,\dots,n$, given by the left fold

$$
(M_0,S_0)=(M_h,\;M_hz_h),\qquad (M_k,S_k)=(M_{k-1}+m_k,\;S_{k-1}+m_kz_k)\quad(1\le k\le n).
$$

The record's *total mass* is $M(R)=M_n$, and its *first vertical moment of mass about the datum plane* is $S(R)=S_n$, in mass times length. Each step adds a nonnegative mass, so $M_k\ge M_{k-1}$ and, by induction on $k$, $M_k\ge M_h>0$ for every $k$. Hence $M(R)>0$, and the quotient $S(R)/M(R)$ is defined without any convention for division by zero.

## Folding the toy ferry's records

The hull entry is 2.40 kg at 4 cm, measured from the bottom of the hull. Each record below adds at most one payload entry.

| Record | Step $k$ | Entry folded in (kg, cm) | Total mass $M_k$ (kg) | First moment $S_k$ (kg·cm) |
| --- | ---: | --- | ---: | ---: |
| All records | 0 | hull (2.40, 4) | 2.40 | 9.60 |
| Empty list | (stops at 0) | none | 2.40 | 9.60 |
| A: low payload | 1 | (0.80, 2) | 3.20 | 11.20 |
| B: high payload | 1 | (0.80, 10) | 3.20 | 17.60 |
| Zero-mass payload | 1 | (0, 10) | 2.40 | 9.60 |

Step 1 adds $0.80\times2=1.60$ kg·cm in record A and $0.80\times10=8.00$ kg·cm in record B. A zero-mass entry leaves both totals unchanged, whatever height it records. All heights here are positive because the datum is the bottom; with a datum higher up, some heights are negative and the fold is the same.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, [§9.6, “Center of Mass”](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass): Eq. (9.19) for the total mass $M=\sum_j m_j$ of a system of particles, and Eq. (9.32), $r_{\mathrm{CM},z}=\frac1M\sum_j m_jz_j$, whose sum $\sum_j m_jz_j$ is the moment that $S$ accumulates. The section's problem-solving strategy “Calculating the Center of Mass” leaves the choice of origin free. The fold computes these sums one entry at a time.
