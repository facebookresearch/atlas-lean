# Binary edge profiles for jigsaw pieces

In the construction of Banbara, Minato, Ono and Uehara, a colored jigsaw square is represented by a small polyomino. Along the side labeled $i>0$, the shape carries a zigzag profile encoding the digits of $i$ in binary. The side labeled $\bar i$ has the negative profile: its recesses receive the protrusions of the side labeled $i$. The boundary color $0$ has its own profile, shared by the two sets of pieces; their nonzero colors are chosen disjointly.

For a palette $C$, the resulting polyomino for each piece has $O((\log |C|)^2)$ unit cells. In the construction for Theorem 5 the number of colors is linear in the input size $n$, giving $O((\log n)^2)$ cells per piece. This is a bound on a **piece**, not on the area of a tiled region.

## Depends on

- [Color-matched square jigsaw tilings](color-matched-square-jigsaws.md)

## Sources

- M. Banbara, S. Minato, H. Ono and R. Uehara, “On the Computational Complexity of Generalized Common Shape Puzzles”, [SOFSEM 2024](https://doi.org/10.1007/978-3-031-52113-3_4), pp. 55–68. [arXiv:2305.10749v1](https://arxiv.org/abs/2305.10749v1), §4, Figure 6 and its caption on p. 10; proof outline of Theorem 5, pp. 10–11 (profiles, common boundary color, and area bounds).
