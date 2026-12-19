# Choosing a hashing modulus with few heavy elements

For a finite set $S$ of integers and a natural number $M$, let $\mathrm{coll}(S, M)$ be the number of ordered pairs $(x, y)$ of elements of $S$ with $x \ne y$ and $x \equiv y \pmod{M}$ (congruence modulo $0$ is equality, so no pair collides modulo $0$), and call $s \in S$ **heavy** for $M$ if some element of $S$ other than $s$ is congruent to $s$ modulo $M$; write $H(S, M)$ for the set of heavy elements. Let $Q$ be a nonempty finite set of natural numbers, and let $n$ and $\Lambda$ be natural numbers with $18 n \Lambda^2 \le |Q|^2$ (that is, $|Q| \ge \sqrt{18 n}\,\Lambda$). Let $S_1$, $S_2$, $S_3$ be finite sets of integers such that, for each of them, every difference $x - y$ of two distinct elements $x, y$ of that set is divisible by at most $\Lambda$ elements of $Q$. Then the modulus $M = pq$ can be chosen in two stages:

1. some $p \in Q$ satisfies $\mathrm{coll}(S, p) \cdot |Q| \le 3 \Lambda |S|^2$ for each $S \in \{S_1, S_2, S_3\}$;
2. for every $p \in Q$ with this property, some $q \in Q$, possibly equal to $p$, satisfies $\mathrm{coll}(S, pq) \cdot |Q|^2 \le 9 \Lambda^2 |S|^2$ and $2n \cdot |H(S, pq)| \le |S|^2$ for each $S \in \{S_1, S_2, S_3\}$.

So exhaustive search through $Q$ for such a $p$, followed by a search through $Q$ for a $q$ that completes it, finds $p, q \in Q$ for which each of the three sets $S$ has at most $9 \Lambda^2 |S|^2/|Q|^2$ colliding pairs and, when $n \ge 1$, at most $|S|^2/(2n)$ heavy elements modulo $pq$.

## Remarks

**The source's claims beyond the statement above.** Chan and He (SOSA 2020, Section 5, "Still faster derandomization", p. 6) choose $p$ and $q$ among the primes of two ranges $[m_1/2, m_1)$ and $[m_2/2, m_2)$, find each by trying every prime of its range, and give their bounds up to polylogarithmic factors.

## Sources

- T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in Algorithms (SOSA), 2020, Section 5, "Still faster derandomization" (p. 6 of the published version; the link is an open copy of it), <https://people.csail.mit.edu/virgi/6.s078/papers/sosa3sum.pdf>.
