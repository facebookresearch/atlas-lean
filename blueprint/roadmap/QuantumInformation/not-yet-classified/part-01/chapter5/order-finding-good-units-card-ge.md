# Corrected Nielsen & Chuang Theorem 5.3 (= Theorem A4.13), as a cardinality bound

Let $N > 1$ be an odd natural number with $m$ distinct prime factors. For a unit $x$ of
$\mathbb{Z}/N\mathbb{Z}$ whose multiplicative order $r$ is even and for which $x^{r/2} \ne -1$, call
$x$ good. Then

$$(2^{m-1} - 1)\,\varphi(N) \le 2^{m-1} \cdot \#\{x \in (\mathbb{Z}/N\mathbb{Z})^\times : x \text{ is good}\},$$

where $\varphi$ is Euler's totient function. Equivalently, as $\varphi(N) > 0$, a unit drawn
uniformly at random is good with probability at least $1 - 1/2^{m-1}$.

## Remarks

**The source's version.** Nielsen and Chuang's Theorem 5.3 (p. 203), restated as their Theorem A4.13
(p. 634), takes $N = p_1^{\alpha_1} \cdots p_m^{\alpha_m}$, "the prime factorization of an odd composite
positive integer", an integer $x$ chosen uniformly at random among those co-prime to $N$ and its
order $r$ modulo $N$, and bounds below, in their Eq. (5.60) and (A4.32), the probability that $r$
is even and $x^{r/2} \not\equiv -1 \pmod N$, the event that the statement above calls a good unit.
Their errata list corrects the bound: "Theorem 5.3 should be amended so that the lower bound in
Eq. (5.60) is $1 - 1/2^{m-1}$" (entry "pp 203"), and "In the statement of Theorem A4.13, the
probability in Eq. (A4.32) should be bounded below by $1 - 1/2^{m-1}$, not $1 - 1/2^m$" (entry
"pp 634"), explaining that the proof's error "is to assume that this implies, based on Lemma
A4.12, that the probability that $r$ is odd or $x^{r/2} = -1 \pmod N$ is at most $1/2^m$" (same
entry).

## Expansion

Derived here, not stated in the source: at $N = 21 = 3 \cdot 7$, $m = 2$ and $\varphi(21) = 12$.
The units $1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20$ have orders $1, 6, 3, 6, 2, 6, 6, 2, 3, 6, 6,
2$, and for those of even order $x^{r/2}$ is $8, 20, 8, 13, 8, 13, 20, 13, 20$ for
$x = 2, 5, 8, 10, 11, 13, 17, 19, 20$, where $20 \equiv -1$. So the good units are
$2, 8, 10, 11, 13, 19$, exactly $6$ of the $12$: the statement holds with equality,
$(2 - 1) \cdot 12 = 2 \cdot 6$, and a bound of $1 - 1/2^m = 3/4$ fails, as it would need $9$ good
units. For $m = 1$, that is for $N$ an odd prime or a power of one, $2^{m-1} - 1 = 0$ and the
bound reads $0 \le \#\{x \text{ good}\}$; so the odd primes, which the source's "odd composite"
leaves out, add only trivial cases, and for prime powers the corrected bound is trivial too. At
$N = 9$, an odd composite with $m = 1$, the units form a cyclic group whose only element of order
$2$ is $-1$, so no unit is good: the statement reads $0 \le 0$, while $1 - 1/2^m = 1/2$ fails. At $N = 6$, which is even and so outside the statement, the units are $1$, of order $1$, and
$5$, of order $2$ with $5 \equiv -1$, so no unit is good, and with $m = 2$ and $\varphi(6) = 2$ the
inequality would read $2 \le 0$.

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press (2000), Theorem 5.3, Eq. (5.60) (p. 203), and Theorem A4.13, Eq. (A4.32) (p. 634), the pages as the errata list places these entries. Read in the Internet Archive's copy of this printing, item `quantumcomputati0000niel` (<https://archive.org/details/quantumcomputati0000niel>), through its full-text search snippets only: the fragment quoted in the Remarks, "the prime factorization of an odd composite positive integer", comes from those snippets, in which the printed bound of Eq. (5.60) is not legible.
- M. A. Nielsen and I. L. Chuang, *Errata list for "Quantum Computation and Quantum Information"* (October 7, 2004), entries "pp 203" and "pp 634", formerly at `https://www.michaelnielsen.org/qcqi/errata/errata.pdf`, archived copy <https://web.archive.org/web/20260420184248/https://www.michaelnielsen.org/qcqi/errata/errata.pdf>.
