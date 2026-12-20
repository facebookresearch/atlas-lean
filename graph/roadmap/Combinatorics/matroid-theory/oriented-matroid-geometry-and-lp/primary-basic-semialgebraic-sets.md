# Primary basic semialgebraic sets

A basic semialgebraic set is the solution set in $\mathbb{R}^n$ of finitely many polynomial equations $f = 0$, strict inequalities $g < 0$ and non-strict inequalities $h \le 0$ with integer coefficients; it is primary when no non-strict inequality occurs.

Let $n \ge 1$ and let

$$
\Omega = \bigl(f_1, \dots, f_r;\ g_1, \dots, g_s;\ h_1, \dots, h_t\bigr)
$$

be a finite collection of polynomials in $\mathbb{Z}[x_1, \dots, x_n]$, where any of $r, s, t \ge 0$ may be zero. The **basic semialgebraic set** defined by $\Omega$ is

$$
V(\Omega) = \{x \in \mathbb{R}^n : f_i(x) = 0 \text{ for } 1 \le i \le r,\ g_i(x) < 0 \text{ for } 1 \le i \le s,\ h_i(x) \le 0 \text{ for } 1 \le i \le t\}.
$$

A basic semialgebraic set is **primary** if it is $V(\Omega)$ for a collection $\Omega$ with $t = 0$, that is, one defined by polynomial equations and strict polynomial inequalities only. Every polynomial here has integer coefficients, so these sets are defined over $\mathbb{Z}$.

With $r = s = t = 0$ the set $V(\Omega)$ is all of $\mathbb{R}^n$, and the collection whose only member is the constant equation polynomial $f_1 = 1$ ($r = 1$, $s = t = 0$) gives the empty set; both sets are primary.

## Remarks

The source's claims beyond the statement above. The finite set $\{0, 1\}$ and the open interval $(0, 1)$ are primary basic semialgebraic subsets of $\mathbb{R}$, while the closed interval $[0, 1]$ is a basic semialgebraic set that is not primary (Richter-Gebert 1995, §2.2, p. 4). The realization space of a chirotope is a primary semialgebraic set: it is cut out by fixing some matrix entries and prescribing the signs of determinants (Richter-Gebert 1995, §2.2, p. 4). Richter-Gebert and Ziegler make the same observation for realization spaces of polytopes (Richter-Gebert and Ziegler 1995, §1, p. 3 of the arXiv version). Richter-Gebert and Ziegler write the strict inequalities as $g_j > 0$, which describes the same sets after replacing $g_j$ by $-g_j$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jürgen Richter-Gebert, "Mnëv's universality theorem revisited", *Séminaire Lotharingien de Combinatoire* 34 (1995), Article B34h, §2.2, pp. 3–4, <https://www.mat.univie.ac.at/~slc/s/s34berlin.html>.
- Jürgen Richter-Gebert and Günter M. Ziegler, "Realization spaces of 4-polytopes are universal", *Bulletin of the American Mathematical Society (N.S.)* 32(4) (1995), 403–412, <https://doi.org/10.1090/S0273-0979-1995-00604-X> (not read; unverified); arXiv version arXiv:math/9510217v1, §1, p. 3, <https://arxiv.org/abs/math/9510217v1>.
