# Uniform polynomial approximants interpolating a finite set

If $f:[a,b]\to\mathbb R$ is continuous and $S\subseteq\mathbb R$ is finite, there are real
polynomials $p_n$ converging uniformly to $f$ on $[a,b]$ such that $p_n(t)=f(t)$ for every
$n$ and every $t\in S$. The nodes need not lie in $[a,b]$: the approximation is made on the
compact set $[a,b]\cup S$, on which $f$ is continuous because $S$ is finite.

## Sources

- Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7, Exercise 11.7.14(a,b) (posed as an exercise), p. 191, asks for agreement at two or finitely many prescribed points of $[a,b]$; that case $S\subseteq[a,b]$ is the special case. Uniform approximation in addition to that agreement is derived here using Theorem 11.7.1, p. 179, and the Stone–Weierstrass theorem on $[a,b]\cup S$. Lebl also mentions finite-node corrections after Corollary 11.7.4, p. 183.
