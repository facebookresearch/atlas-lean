# Comparison of return displacements at consecutive convergents

Let $f$ be an orientation-preserving $C^k$ diffeomorphism of the circle $\mathbb R/\mathbb Z$, with $k\ge3$ an integer, whose rotation number (the class modulo $\mathbb Z$ of $\lim_{n\to\infty}F^n(0)/n$, for a lift $F:\mathbb R\to\mathbb R$ of $f$) has an irrational real representative $\alpha$. For consecutive convergents $p/q$ and $P/Q$ of $\alpha$, with $p$ and $P$ integers and $q$ and $Q$ positive integers, and for $x\in\mathbb R/\mathbb Z$, put $m(x)=|f^q(x)-x|$ and $\tilde m(x)=|f^Q(x)-x|$, and put $M=\max_x m(x)$, the maximum over $x\in\mathbb R/\mathbb Z$. Put $a_q=|q\alpha-p|$ and $a_Q=|Q\alpha-P|$. There exists $C>0$, depending only on $f$ and $k$, such that for every pair of consecutive convergents $p/q$, $P/Q$ of $\alpha$ and every $x$,

$$|\tilde m(x)-(a_Q/a_q)m(x)|\le C[M^{(k-1)/2}m(x)+M^{1/2}\tilde m(x)].$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define the convergents $p_n/q_n$ of an irrational number (Yoccoz, p. 335).
- Define the Schwarzian derivative $Sg=D^2\log Dg-\frac12(D\log Dg)^2$ of a $C^3$ diffeomorphism $g$ (Yoccoz, p. 336).
- Prove that $1/q_{n+1}>(-1)^n(q_n\alpha-p_n)=\|q_n\alpha\|>1/(2q_{n+1})$ for $n\ge1$, where $p_n/q_n$ are the convergents of $\alpha$ and $\|t\|$ is the distance from $t$ to the nearest integer (used without proof in Yoccoz, p. 336, citing Lang and Herman, Chapter V).
- Prove that $\|j\alpha\|\ge\|q_n\alpha\|$ for $n\ge1$ and $0<j<q_{n+1}$, where $p_n/q_n$ are the convergents of $\alpha$ and $\|t\|$ is the distance from $t$ to the nearest integer (used without proof in Yoccoz, p. 336, citing Lang and Herman, Chapter V).
- Prove that $\|q_n\alpha\|>2\|q_{n+2}\alpha\|$ for $n\ge1$, where $p_n/q_n$ are the convergents of $\alpha$ and $\|t\|$ is the distance from $t$ to the nearest integer (used without proof in Yoccoz, p. 336, citing Lang and Herman, Chapter V).
- Prove that for every $x$, with $I_x=(x,f^q(x))$ and $J_x=(f^{-q}(x),f^q(x))$, the intervals $f^i(I_x)$ for integers $0\le i<Q$ are disjoint and the intervals $f^i(J_x)$ for integers $0\le i<Q$ cover $\mathbb R/\mathbb Z$ (Yoccoz, Section 3, Lemma 1, p. 338).
- Prove that for every $l\ge1$ there is $C>0$, depending only on $f$ and $l$, such that for every pair of consecutive convergents $p/q$, $P/Q$ of $\alpha$ and every $x\in\mathbb R/\mathbb Z$, $\sum_{i=0}^{Q-1}(Df^i(x))^l\le CM^{l-1}/m(x)^l$ (Yoccoz, Lemma 3, p. 340).
- Prove that there is $C>0$, depending only on $f$, such that for every pair of consecutive convergents $p/q$, $P/Q$ of $\alpha$, every $x\in\mathbb R/\mathbb Z$ and every integer $0\le n\le Q$, $|Sf^n|_0\le CM/m^2$, $|Sf^n(x)|\le CM/m(x)^2$, $|D\log Df^n|_0\le CM^{1/2}/m$ and $|D\log Df^n(x)|\le CM^{1/2}/m(x)$, where $|\phi|_0$ is the sup norm (Yoccoz, Section 4, Lemma 4, p. 340).
- Prove that there is $C>0$, depending only on $f$, such that $|\log Df^q|_0\le CM^{1/2}$ for every convergent $p/q$ of $\alpha$, with $|\cdot|_0$ the sup norm (Yoccoz, Section 5, Proposition 1, p. 342).

## Sources

- Jean-Christophe Yoccoz, [*Conjugaison différentiable des difféomorphismes du cercle dont le nombre de rotation vérifie une condition diophantienne*](https://www.numdam.org/item/ASENS_1984_4_17_3_333_0/), Ann. Sci. ÉNS (4) 17 (1984), 333–359: convergents and the Diophantine reformulation, pp. 335–336; Section 3, Lemma 1, p. 338; Lemma 3, p. 340; Section 4, Lemma 4, p. 340; Section 5, Proposition 1, p. 342; Section 6, Proposition 2 and Corollary, pp. 342–345.
