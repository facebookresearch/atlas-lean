# Strong Birch and Swinnerton-Dyer conjecture

The strong Birch and Swinnerton-Dyer conjecture asserts finiteness of $\text{Ш}(E/\mathbb{Q})$, rank equality $r = \operatorname{ord}_{s=1} L(E, s)$, and an exact leading-coefficient formula expressing $L^{(r)}(E, 1)/r!$ in terms of $\Omega_E$, $R_{E/\mathbb{Q}}$, $|\text{Ш}(E/\mathbb{Q})|$, $\prod_p c_p$, and $|E(\mathbb{Q})_{\mathrm{tors}}|^2$.

**Conjecture (Strong Birch and Swinnerton-Dyer).** Let $E$ be an elliptic curve over $\mathbb{Q}$ of Mordell–Weil rank $r = \operatorname{rk} E(\mathbb{Q})$, and let $L(E, s)$ be the entire analytic continuation of its Hasse–Weil $L$-function. Then:

1. the Shafarevich–Tate group $\text{Ш}(E/\mathbb{Q})$ is finite;
2. $\operatorname{ord}_{s = 1} L(E, s) = r$;
3. the leading Taylor coefficient of $L(E, s)$ at $s = 1$ is given by

$$
\lim_{s \to 1} \frac{L(E, s)}{(s - 1)^r} = \frac{L^{(r)}(E, 1)}{r!} = \frac{\Omega_E \cdot R_{E/\mathbb{Q}} \cdot |\text{Ш}(E/\mathbb{Q})| \cdot \prod_{p} c_p}{|E(\mathbb{Q})_{\mathrm{tors}}|^2},
$$

where $\Omega_E = \int_{E(\mathbb{R})} |\omega_E|$ is the real period (integrating over all $c_\infty \in \{1, 2\}$ real components of $E(\mathbb{R})$), $R_{E/\mathbb{Q}} > 0$ is the elliptic regulator of the Néron–Tate height pairing $\langle \cdot, \cdot \rangle_E$, $c_p = [E(\mathbb{Q}_p) : E^0(\mathbb{Q}_p)]$ are the local Tamagawa numbers (equal to $1$ for all but finitely many $p$), and $|E(\mathbb{Q})_{\mathrm{tors}}| \in \{1, \dots, 10, 12, 16\}$ is the order of the rational torsion subgroup.

## Expansion

This is an open conjecture. Known supporting results and partial cases include:

- invariance of finiteness of $\text{Ш}(E/\mathbb{Q})$ and of the strong BSD leading-coefficient quotient under $\mathbb{Q}$-isogeny (Cassels 1965);
- finiteness of $\text{Ш}(E/\mathbb{Q})$ for all elliptic curves over $\mathbb{Q}$ with $\operatorname{ord}_{s=1} L(E, s) \le 1$ (Gross–Zagier–Kolyvagin);
- exact $p$-part of the leading-coefficient formula for CM curves with $L(E, 1) \ne 0$ and $p \nmid |\mathcal{O}_K^\times|$ (Rubin 1991), and for ordinary primes $p \ge 3$ under mild residual-representation hypotheses via the Iwasawa main conjecture for $\mathrm{GL}_2$ (Skinner–Urban 2014).

## Depends on

- [Weak Birch and Swinnerton-Dyer conjecture](weak-bsd-conjecture.md), for the rank equality $r = \operatorname{ord}_{s=1} L(E, s)$
- [Elliptic regulator of an elliptic curve over a number field](../mordell-weil-and-descent/elliptic-regulator.md), for the elliptic regulator $R_{E/\mathbb{Q}}$
- [Néron differential and real period of an elliptic curve over Q](neron-differential-and-real-period.md), for the real period $\Omega_E$
- [Local Tamagawa number of an elliptic curve](local-tamagawa-number.md), for the local Tamagawa numbers $c_p$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for the Shafarevich–Tate group $\text{Ш}(E/\mathbb{Q})$
- [Mazur's torsion theorem](../../mazur-s-torsion-theorem/mazur-torsion.md), for finiteness and classification of $E(\mathbb{Q})_{\mathrm{tors}}$

## Proof depends on

- [Weak Birch and Swinnerton-Dyer conjecture](weak-bsd-conjecture.md), for the order of vanishing $r$
- [Finiteness and Kodaira-type bounds for local Tamagawa numbers](tamagawa-number-finiteness-and-bounds.md), ensuring $\prod_p c_p$ is a finite positive integer
- [Positive definiteness of the Néron–Tate height pairing](../mordell-weil-and-descent/positive-definiteness-of-neron-tate-pairing.md), ensuring $R_{E/\mathbb{Q}} > 0$
- [A finite Shafarevich–Tate group of an elliptic curve has square order](square-order-of-finite-sha.md), showing $|\text{Ш}(E/\mathbb{Q})|$ is a square whenever finite

## Sources

- B. J. Birch and H. P. F. Swinnerton-Dyer, [*Notes on elliptic curves. II*](https://doi.org/10.1515/crll.1965.218.79), J. Reine Angew. Math. 218 (1965), 79–108, §1.
- Andrew Wiles, [*The Birch and Swinnerton-Dyer Conjecture*](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf), in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, pp. 31–44, introduction, Remark 1 (the refined conjecture).
- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Appendix C, Conjecture C.16.5(b), p. 452; for the pairing of the linked height page, Silverman's statement carries an extra factor $2^r$ (see his footnote 1, p. 451).
- J. E. Cremona, [*Algorithms for Modular Elliptic Curves*](https://johncremona.github.io/book/fulltext/index.html), 2nd ed., Cambridge University Press, 1997, §3.4, pp. 71–72 (the canonical height, the height pairing and the regulator in the normalization of clause 3), and the introduction to Table 4, p. 313 (the quantity $S = \frac{L^{(r)}(f, 1)}{r!\,\Omega(f)} \cdot \frac{|T|^2}{(\prod c_p) R}$, which according to the conjecture equals the order of the Tate–Shafarevich group).
