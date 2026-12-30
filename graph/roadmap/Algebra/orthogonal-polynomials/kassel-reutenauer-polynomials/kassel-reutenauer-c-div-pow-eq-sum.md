# $C_n(q)/q^n$ as a sum over the solutions of $h(h + 1 + 2a) = 2n$

Let $n \ge 0$, let
$\bar P_n$ be the Kassel–Reutenauer polynomial, and write $C_n(q)/q^n$ for the Laurent polynomial
$(q - 2 + q^{-1})\,\bar P_n(q + q^{-1})$ in $\mathbb{Z}[q, q^{-1}]$. Then

$$\frac{C_n(q)}{q^n} = \sum_{(h, a)} (-1)^h \left(q^a + q^{-a}\right),$$

where the sum runs over the pairs of integers $(h, a)$ with $1 \le h \le 2n$, $-n \le a \le n$
and $h(h + 1 + 2a) = 2n$. Moreover, if $h, h'$ are positive integers and $a, a'$ are
integers with $h(h + 1 + 2a) = 2n$, $h'(h' + 1 + 2a') = 2n$ and $|a| = |a'|$, then $h = h'$
and $a = a'$.

For $n \ge 1$, every pair of integers $(h, a)$ with $h \ge 1$ and $h(h + 1 + 2a) = 2n$ satisfies
$h \le 2n$ and $|a| \le n$, so the sum runs over all such pairs.

The source's Lemma 5.2 is the special case $n \ge 1$. At $n = 0$ both sides of the identity are
$0$, since $\bar P_0 = 0$ by the library's convention and no $h$ satisfies $1 \le h \le 0$; and
the uniqueness claim holds because $h \ge 1$ and $h(h + 1 + 2a) = 0$ force $a < 0$.

## Sources

- C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of Integer Sequences 29 (2026), Article 26.4.4, Lemma 5.2 (`jis-2026-26.4.4-lem-22`).
