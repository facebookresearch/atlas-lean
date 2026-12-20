# Point–line duality

Let $\mathcal N$ be the type of nonvertical affine lines in $\mathbb R^2$: an affine line belongs to $\mathcal N$ when it contains two points with different first coordinates.

There is an equivalence

$$
D:\mathbb R^2\simeq\mathcal N
$$

with the following coordinate formulas. Write $p^*=D(p)$ for the dual line of a point $p$, and $\ell^*=D^{-1}(\ell)$ for the dual point of a nonvertical line $\ell$. A point $p=(a,b)$ is sent to the affine graph

$$
D(p):\quad y=ax-b.
$$

Conversely, if a nonvertical line is written as the affine graph $y=sx+t$, then

$$
D^{-1}(y=sx+t)=(s,-t).
$$

Thus the point-to-line and line-to-point assignments are inverse.

## Sources

- D. Halperin and M. Sharir, "Arrangements", Chapter 28 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017, <https://doi.org/10.1201/9781315119601>: Section 28.7, the duality transform mapping $(a, b)$ to the line $y = ax - b$ and the line $y = cx + d$ to the point $(c, -d)$.
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 6, "Point-Line Duality".
