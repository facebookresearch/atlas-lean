# Fourier–Motzkin elimination

The orthogonal projection of any H-polyhedron in $\mathbb{R}^{n+1}$ onto $\mathbb{R}^n$ is again an H-polyhedron, described explicitly by combining every upper bound and every lower bound on the eliminated variable.

Let $n \ge 0$ and $m \ge 0$, let $A \in \mathbb{R}^{m \times n}$ have rows $a_1^\top, \dots, a_m^\top$, let $d \in \mathbb{R}^m$, and let $b \in \mathbb{R}^m$. Define the polyhedron

$$
P = \{ (x, y) \in \mathbb{R}^n \times \mathbb{R} : a_i^\top x + d_i y \le b_i \text{ for all } i = 1, \dots, m \}
$$

and partition $\{1, \dots, m\}$ into $I_+ = \{ i : d_i > 0 \}$, $I_- = \{ j : d_j < 0 \}$, and $I_0 = \{ k : d_k = 0 \}$. Then the projection $\pi(P)$ of $P$ onto $\mathbb{R}^n$ (all $x$ admitting $y \in \mathbb{R}$ with $(x, y) \in P$) is the H-polyhedron of all $x \in \mathbb{R}^n$ satisfying

$$
a_k^\top x \le b_k \quad (k \in I_0), \qquad \frac{a_i^\top x - b_i}{d_i} + \frac{a_j^\top x - b_j}{-d_j} \le 0 \quad (i \in I_+,\; j \in I_-).
$$

Both denominators $d_i > 0$ and $-d_j > 0$ are strictly positive. By induction on the number of eliminated coordinates, every linear image of a polyhedron is a polyhedron, and if $A, d, b$ are rational then the projected inequality system is rational.

## Proof idea

For fixed $x \in \mathbb{R}^n$, a real number $y$ satisfies $a_i^\top x + d_i y \le b_i$ for all $i$ if and only if $a_k^\top x \le b_k$ for all $k \in I_0$ and

$$
\max_{j \in I_-} \frac{a_j^\top x - b_j}{-d_j} \le y \le \min_{i \in I_+} \frac{b_i - a_i^\top x}{d_i},
$$

where the maximum over an empty $I_-$ is $-\infty$ and the minimum over an empty $I_+$ is $+\infty$. Such a $y \in \mathbb{R}$ exists if and only if every lower bound is at most every upper bound.

## Depends on

- [Polyhedral cones, H-polyhedra, and recession cones](polyhedral-cone-and-recession-cone.md)

## Proof depends on

- [Polyhedral cones, H-polyhedra, and recession cones](polyhedral-cone-and-recession-cone.md)

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 12 (§12.2), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Lecture 1 (§1.2), <https://doi.org/10.1007/978-1-4613-8431-1>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 3 (§3.2), <https://doi.org/10.1007/978-3-319-11008-0>
