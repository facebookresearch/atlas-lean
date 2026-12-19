# Grundy number of a chocolate bar with a height function

Let $s \in \mathbb{N}$ and
$F : \mathbb{N}^s \to \mathbb{N}$. In the formal game at $(x, y)$, with $x \in \mathbb{N}^s$ and
$y \in \mathbb{N}$, a move either lowers one coordinate $x_i$ to some $a < x_i$, clamping the
height to $\min(F(x'), y)$ for the new position $x'$, or lowers the height $y$ to some $v < y$.
The value at $(x, y)$ is the mex (least natural number not attained) of the values of the
positions reachable in one move. This recursion is defined for every $F$, every
$x \in \mathbb{N}^s$ and every $y \in \mathbb{N}$.

When $F$ is monotone for the coordinatewise order and $y \le F(x)$, the value is the Grundy number
of the $(s + 1)$-dimensional chocolate bar $\mathrm{CB}(F, x_1, \dots, x_s, y)$, which has, at
each $u = (u_1, \dots, u_s)$ with $u_t \le x_t$ for all $t$, a column of height
$\min(F(u), y) + 1$. For $F$ that is not monotone, a formal move need not agree with a geometric
cut of the bar.

## Sources

- Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025), Article G3, Definitions 14, 15, 16 and 17 (and Definition 13 with second function $0$).
