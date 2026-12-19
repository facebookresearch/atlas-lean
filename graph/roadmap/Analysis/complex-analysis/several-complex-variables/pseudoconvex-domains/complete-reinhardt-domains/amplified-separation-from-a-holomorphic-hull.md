# Amplified separation from a holomorphic hull

**Lemma (Lebl, §2.6, Exercise 2.6.14).** Let $U\subseteq\mathbb C^n$ be a domain, where $n\geq 1$, let $K$ be a nonempty compact subset of $U$, and let $p\in U\setminus\widehat K_U$, where $\widehat K_U$ is the holomorphic hull of $K$ in $U$. Given an integer $j\geq 1$ and a real number $B>0$, there is a holomorphic function $f$ on $U$ such that

$$
\sup_{z\in K}|f(z)|\leq 2^{-j},\qquad |f(p)|\geq B.
$$

## Depends on

- [Holomorphic hull in a domain](../cartan-thullen-criterion/relative-holomorphic-hull.md)

## Proof

Since $p$ lies outside the hull, some holomorphic function $g$ on $U$ satisfies $|g(p)|>M$, where $M=\sup_{z\in K}|g(z)|$. If $M=0$, take $f=B g/g(p)$: this vanishes on $K$ and has value $B$ at $p$.

If $M>0$, choose a real number $c$ with $M<c<|g(p)|$. The ratio $M/c$ is less than $1$, while $|g(p)|/c$ is greater than $1$. Choose a positive integer $N$ large enough that $(M/c)^N\leq 2^{-j}$ and $(|g(p)|/c)^N\geq B$. Then $f=(g/c)^N$ meets both bounds.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.6, Definition 2.6.1, p. 98; the summand bounds in the proof of Theorem 2.6.3(iii) ⇒ (i), p. 101; Exercise 2.6.14, p. 102.
