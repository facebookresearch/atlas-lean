# $2$-adic multisection of the infinite $q$-Pochhammer symbol

Write
$(x; y)_\infty = \prod_{k \ge 0} (1 - x y^k)$ for the infinite $q$-Pochhammer symbol, where $x$
and $y$ are complex and $|y| < 1$. For complex numbers $a$ and $q$ with $|q| < 1$,
$\prod_{j \ge 0} \bigl((a q^{2^j - 1}; q^{2^{j+1}})_\infty /
(a q^{2^{j+1} - 1}; q^{2^{j+1}})_\infty\bigr)^{2^j} = (a; q)_\infty$, where a quotient with denominator $0$ is read as $0$.

## Remarks

The source's version. Vignat and Milgram (Section 8, Proposition 19) work with the q-Pochhammer symbol $(a; q)_\infty = \prod_{k\ge 0}(1 - aq^k)$ for $q \in \mathbb{C}$ with $|q| \lt 1$, and extend their result to the general symbol (148) through the sequence $a_n = 1 - aq^{n-1}$, $n \ge 1$ (166). Their Proposition 20 is the multisection formula $\prod_{j\ge 0}\left(\frac{(aq^{2^j-1}; q^{2^{j+1}})_\infty}{(aq^{2^{j+1}-1}; q^{2^{j+1}})_\infty}\right)^{2^j} = (a; q)_\infty$ (167) (Section 8). It rests on their identity (8), $\prod_{j\ge 0, n\ge 1}\left(\frac{a_{(2n-1)\cdot 2^j}}{a_{(2n)\cdot 2^j}}\right)^{2^j} = \prod_{m\ge 1} a_m$, valid for any sequence $(a_m)$ whose infinite product $\prod_{m\ge 1} a_m$ converges absolutely (Section 2). The source divides without a condition that the denominators are nonzero.

## Expansion

Derived here, not stated in the source: the denominator $(a q^{2^{j+1} - 1}; q^{2^{j+1}})_\infty = \prod_{k \ge 0} (1 - a q^{2^{j+1}(k+1) - 1})$ vanishes only when $a q^m = 1$ for some $m = 2^{j+1}(k+1) - 1 \ge 1$, and then the factor $1 - a q^m$ of $(a; q)_\infty$ vanishes too. So whenever a denominator is $0$, the right side is $0$, and so is the left side, whose $j$-th factor is then $0$ under the reading of a quotient by $0$ as $0$.

## Sources

- Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 20 (`jis-2024-24.5.5-prop-20`).
