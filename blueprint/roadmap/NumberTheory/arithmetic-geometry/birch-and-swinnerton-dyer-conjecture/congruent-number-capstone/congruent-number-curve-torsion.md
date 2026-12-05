# Torsion subgroup of the congruent-number elliptic curve

For every squarefree positive integer $n$, the rational torsion subgroup of the congruent-number elliptic curve $E_n \colon y^2 = x^3 - n^2 x$ consists solely of $O$ and the three $2$-torsion points $(0, 0)$, $(n, 0)$, and $(-n, 0)$, forming a group isomorphic to $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ of order $4$.

Let $n \ge 1$ be a squarefree positive integer, and let $E_n \colon y^2 = x^3 - n^2 x$ over $\mathbb{Q}$ (an elliptic curve with discriminant $\Delta(E_n) = 64 n^6 \ne 0$). Then the rational torsion subgroup of $E_n$ is

$$
E_n(\mathbb{Q})_{\mathrm{tors}} = \{O, (0, 0), (n, 0), (-n, 0)\} \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
$$

of cardinality $|E_n(\mathbb{Q})_{\mathrm{tors}}| = 4$. In particular, for $n = 1$ ($E_1 \colon y^2 = x^3 - x$) we have $E_1(\mathbb{Q})_{\mathrm{tors}} = \{O, (0, 0), (1, 0), (-1, 0)\}$, and for $n = 5$ ($E_5 \colon y^2 = x^3 - 25x$) we have $E_5(\mathbb{Q})_{\mathrm{tors}} = \{O, (0, 0), (5, 0), (-5, 0)\}$.

## Proof sketch

The four points $O, (0, 0), (n, 0), (-n, 0)$ satisfy $2P = O$ and form a subgroup isomorphic to $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, so $4 \mid |E_n(\mathbb{Q})_{\mathrm{tors}}|$.

For $n = 1$, a direct Nagell–Lutz calculation already suffices: here $A = -1$, $B = 0$, and $D = 4A^3 + 27B^2 = -4$. Any affine torsion point $(x, y) \in E_1(\mathbb{Q})_{\mathrm{tors}}$ has $x, y \in \mathbb{Z}$ and either $y = 0$ or $y^2 \mid 4$, i.e. $y^2 \in \{1, 4\}$. Because $x^3 - x = (x - 1)x(x + 1)$ is divisible by $6$ for every integer $x$, while $1, 4 \not\equiv 0 \pmod{6}$, no torsion point has $y \ne 0$.

For general squarefree $n \ge 1$, let $p$ be any odd prime with $p \nmid 2n$ and $p \equiv 3 \pmod{4}$. Then $E_n$ has good reduction at $p$, and $-1$ is a quadratic nonresidue modulo $p$, so pairing $x$ with $-x$ in $x^3 - n^2 x$ yields $|\tilde{E}_n(\mathbb{F}_p)| = p + 1$. Because $p \ge 3$ is an odd prime of good reduction over $\mathbb{Q}$, reduction modulo $p$ is injective on the entire torsion subgroup $E_n(\mathbb{Q})_{\mathrm{tors}}$, so $|E_n(\mathbb{Q})_{\mathrm{tors}}| \mid (p + 1)$ for every prime $p \equiv 3 \pmod{4}$ with $p \nmid n$. (Already for $n = 1$ and $n = 5$, $p = 3$ is a good prime with $|\tilde{E}_n(\mathbb{F}_3)| = 4$, immediately forcing $|E_n(\mathbb{Q})_{\mathrm{tors}}| = 4$.) Choosing primes $p \equiv 3 \pmod{4}$ via Dirichlet's theorem (or ruling out $4$-torsion and odd prime torsion directly) gives $\gcd_p(p + 1) = 4$, hence $|E_n(\mathbb{Q})_{\mathrm{tors}}| = 4$.

## Depends on

- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), for the congruent-number elliptic curve $E_n : y^2 = x^3 - n^2 x$
- [Nagell–Lutz theorem](../mordell-weil-and-descent/nagell-lutz-discriminant-divisibility.md), for the Nagell–Lutz criterion used in torsion determination

## Proof depends on

- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), for the equation $y^2 = x^3 - n^2 x$ and its $2$-torsion points
- [Nagell–Lutz theorem](../mordell-weil-and-descent/nagell-lutz-discriminant-divisibility.md), giving the direct proof for $n = 1$
- [Dirichlet density of primes in an arithmetic progression](../../../distribution-of-primes/primes-in-progressions/dirichlet-density-primes-arithmetic-prog.md), supplying infinitely many primes $p \equiv 3 \pmod{4}$ coprime to $2n$
- [Néron–Ogg–Shafarevich criterion, easy direction](../../../../AlgebraicGeometry/elliptic-curves/good-reduction-torsion-unramified.md), for reduction of torsion at primes of good reduction
- [Minimal discriminant of an elliptic curve over a number field](../../../../AlgebraicGeometry/elliptic-curves/reduction-of-elliptic-curves/minimal-discriminant.md), showing $E_n$ has good reduction at all odd primes $p \nmid n$

## Sources

- Neal Koblitz, [*Introduction to Elliptic Curves and Modular Forms*](https://doi.org/10.1007/978-1-4612-0909-6), 2nd ed., GTM 97, Springer, 1993, Chapter I, §9, Proposition 17, pp. 42–43.
- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter X, §6, Proposition X.6.1(a), pp. 346–347.
