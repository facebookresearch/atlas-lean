# Finite continued fractions for bounded excursions

Fix an integer ceiling $h\ge 1$ for weighted excursions from floor $0$. For $0\le j<h$, put $g_j(x)=(1-c_jz-a_jb_{j+1}z^2x)^{-1}$, where the last map is used only at $x=0$. The length series of the excursions with ceiling $h$ is $g_0\circ\cdots\circ g_{h-1}(0)$.

Define polynomial sequences by $P_0=0$, $P_1=1$, $Q_0=1$, $Q_1=1-c_0z$. For both $Y=P$ and $Y=Q$ use the recurrence

$$
Y_{j+1}=(1-c_jz)Y_j-a_{j-1}b_jz^2Y_{j-1}\qquad(j\ge1).
$$

The same excursion series is $P_h/Q_h$.

## Depends on

- [Weighted altitude excursions](weighted-altitude-excursions.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.4.1, (49)–(50), (53)–(54) and Proposition V.3(ii), (56) and proof (59)–(61), pp. 320–323](https://ac.cs.princeton.edu/home/AC.pdf).
