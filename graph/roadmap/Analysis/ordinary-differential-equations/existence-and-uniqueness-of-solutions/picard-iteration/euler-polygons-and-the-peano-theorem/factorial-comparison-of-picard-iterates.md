# Factorial comparison of Picard iterates

Fix $a\in\mathbb R$, $z\in\mathbb R^n$, and $r,T>0$. Let $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and $Q=[a,a+T]\times B$. For a continuous $f:Q\to\mathbb R^n$, put $M=\max_{(s,y)\in Q}\|f(s,y)\|$, take $b=\min\{T,r/M\}$ when $M>0$ and $b=T$ otherwise, and write $I=[a,a+b]$. On the set $C$ of continuous curves $I\to B$, let $K:C\to C$ be the [Picard integral operator](picard-operator-preserves-closed-state-ball.md), given by $(Ku)(t)=z+\int_a^t f(s,u(s))\,ds$.

For $s\in I$, let $L(s)$ be the supremum of $\|f(s,y)-f(s,w)\|/\|y-w\|$ over distinct $y,w\in B$. Suppose $L(s)$ is finite on $I$ and integrable there, and write $\Lambda(t)=\int_a^t L(s)\,ds$. For every positive integer $m$, every $u,v\in C$, and every $t\in I$, the $m$-fold iterate $K^m$ satisfies

$$
\|(K^m u)(t)-(K^m v)(t)\|\le \frac{\Lambda(t)^m}{m!}\sup_{a\le s\le t}\|u(s)-v(s)\|.
$$

## Depends on

- [The Picard operator preserves the closed state ball](picard-operator-preserves-closed-state-ball.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.3, Theorem 2.5, (2.24), (2.26), and the proof of (2.29), pp. 40–41; §2.2, (2.14)–(2.16), p. 37, for the choice of interval.
