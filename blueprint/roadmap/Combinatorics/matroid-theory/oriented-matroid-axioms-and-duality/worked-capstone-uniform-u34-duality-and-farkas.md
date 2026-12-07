# Worked capstone: rank-3 oriented matroid $U_{3,4}$, duality, and Farkas dichotomy

Four points in convex position in the affine plane lift to a rank-3 uniform oriented matroid $M$ on $E = \{1, 2, 3, 4\}$ whose exact dual $M^*$ has underlying matroid $U_{1,4}$, admitting an exhaustive check of all 24 circuit–cocircuit orthogonality pairs and Minty's/Farkas' dichotomy on element $1$.

Consider the four vertices of the unit square in counterclockwise convex position in $\mathbb{R}^2$, lifted to four vectors in $\mathbb{R}^3$:

$$
v_1 = (0, 0, 1), \qquad v_2 = (1, 0, 1), \qquad v_3 = (1, 1, 1), \qquad v_4 = (0, 1, 1).
$$

Let $M$ be the rank-3 realizable oriented matroid on $E = \{1, 2, 3, 4\}$ defined by $(v_1, v_2, v_3, v_4)$, and let $M^*$ be its [exact dual](exact-dual-oriented-matroid.md) of rank $4 - 3 = 1$.

**Chirotope and underlying matroid.** Every increasing triple $1 \le i < j < k \le 4$ satisfies $\det(v_i, v_j, v_k) = +1 > 0$, so $\chi(i, j, k) = +1$ for all $i < j < k$ and $\underline{M} = U_{3,4}$. The dual chirotope on $1$-tuples is $\chi^*(1) = +1$, $\chi^*(2) = -1$, $\chi^*(3) = +1$, $\chi^*(4) = -1$, so $M^*$ has underlying matroid $(U_{3,4})^* = U_{1,4}$ and is realized in $\mathbb{R}^1$ by the four scalars $w = (+1, -1, +1, -1)$.

**Complete signed circuits of $M$ (signed cocircuits of $M^*$).** Since $v_1 - v_2 + v_3 - v_4 = 0$ spans the 1-dimensional kernel of $[v_1, v_2, v_3, v_4]$, $M$ has exactly $2$ signed circuits (one opposite pair):

$$
C^+ = (+, -, +, -) = (\{1, 3\}, \{2, 4\}) \qquad \text{and} \qquad C^- = (-, +, -, +) = (\{2, 4\}, \{1, 3\}).
$$

These are precisely the $2$ signed cocircuits of $M^*$ (obtained by evaluating the nonzero linear functionals $t \mapsto \pm t$ on $w$).

**Complete signed cocircuits of $M$ (signed circuits of $M^*$).** Each of the $\binom{4}{2} = 6$ pairs of points spans an oriented affine line, yielding $12$ signed cocircuits (six opposite pairs), which are also the $12$ minimal linear dependences among $w_1 = 1, w_2 = -1, w_3 = 1, w_4 = -1$:

- four hull-edge pairs (both remaining points lie in the same open half-plane): $\pm(0, 0, +, +)$ from $\{1, 2\}$, $\pm(+, 0, 0, +)$ from $\{2, 3\}$, $\pm(+, +, 0, 0)$ from $\{3, 4\}$, and $\pm(0, +, +, 0)$ from $\{4, 1\}$;
- two diagonal pairs (the oriented line strictly separates the remaining two points): $\pm(0, +, 0, -)$ from $\{1, 3\}$ and $\pm(+, 0, -, 0)$ from $\{2, 4\}$.

**Exhaustive signed orthogonality.** For every $(X, Y) \in \mathcal{C}(M) \times \mathcal{C}^*(M)$ ($2 \times 12 = 24$ pairs), $|\underline{X} \cap \underline{Y}| = 2$. On each of the four hull-edge pairs (adjacent indices mod $4$), $X$ has opposite signs while $Y$ has equal signs, so the two coordinatewise products are one $+$ and one $-$. On each of the two diagonal pairs ($\{2, 4\}$ or $\{1, 3\}$), $X$ has equal signs while $Y$ has opposite signs, so again the two coordinatewise products are one $+$ and one $-$. Thus $X \perp Y$ holds on all $24$ pairs.

**Minty/Farkas dichotomy on element $1$.** In $M$ (which is acyclic), neither signed circuit is positive ($C^+$ has $2, 4 \in (C^+)^-$ and $C^-$ has $1, 3 \in (C^-)^-$), while element $1$ belongs to the positive cocircuits $(+, +, 0, 0)$ and $(+, 0, 0, +)$ (and symmetrically every $e \in E$ belongs to two positive cocircuits and no positive circuit). Passing to the [reorientation](reorientation-and-reorientation-classes.md) ${}_{-\{2, 4\}} M$ flips $C^+$ to the positive circuit $(+, +, +, +)$ containing $1$, while every cocircuit containing $1$ becomes $\pm(+, -, 0, 0)$, $\pm(+, 0, 0, -)$, or $\pm(+, 0, -, 0)$ (none positive), verifying the opposite branch of the Farkas dichotomy.

## Proof idea

All $3 \times 3$ determinants of $[v_1, v_2, v_3, v_4]$ evaluate directly to $+1$, verifying $\chi(i, j, k) = +1$ for $i < j < k$ and $v_1 - v_2 + v_3 - v_4 = 0$. The dual chirotope formula $\chi^*(i) = \operatorname{sgn}(i, j, k, l)\,\chi(j, k, l)$ gives $(+1, -1, +1, -1)$ immediately. Evaluating the cross-product normals $v_i \times v_j$ on the remaining two vectors enumerates all six cocircuit pairs (lines $y = 0$, $x = 1$, $y = 1$, $x = 0$, $x - y = 0$, and $x + y = 1$) and matches the minimal dependences of $M^*$:

$$
w_1 + w_2 = w_2 + w_3 = w_3 + w_4 = w_4 + w_1 = w_1 - w_3 = w_2 - w_4 = 0.
$$

Orthogonality and the Farkas dichotomy then follow by finite inspection of the $24$ pairs and the signs at coordinate $1$ before and after reorienting $\{2, 4\}$.

## Depends on

- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)
- [Minty's colored lemma and Farkas property for oriented matroids](minty-colored-lemma-and-farkas-property.md)
- [Reorientation and reorientation classes of oriented matroids](reorientation-and-reorientation-classes.md)

## Proof depends on

- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)
- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)
- [Minty's colored lemma and Farkas property for oriented matroids](minty-colored-lemma-and-farkas-property.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§1.1, 3.4 (Theorem 3.4.3, Theorem 3.4.4, and Corollary 3.4.6), and 3.5, <https://doi.org/10.1017/CBO9780511586507>.
- Achim Bachem and Walter Kern, *Linear Programming Duality: An Introduction to Oriented Matroids*, Universitext, Springer, 1992, Chs. 4–5, <https://doi.org/10.1007/978-3-642-58152-6>.
