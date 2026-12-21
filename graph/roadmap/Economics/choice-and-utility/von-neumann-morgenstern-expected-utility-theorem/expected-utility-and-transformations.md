# Expected utility is preserved by positive affine but not by all increasing transformations

Let $X$ be a finite set of outcomes. A lottery $p$ assigns nonnegative weights summing to $1$ to the outcomes; if $X$ is empty there are no lotteries. Write $E_p[u]=\sum_{x\in X}p(x)u(x)$ for the expected utility of $p$ under $u:X\to\mathbb R$. Suppose $u$ represents a relation $\succeq$ on lotteries, meaning that $p\succeq q$ if and only if $E_p[u]\ge E_q[u]$ for all lotteries $p,q$.

For any real $a>0$ and $b\in\mathbb R$, the function $v(x)=au(x)+b$ represents the same relation, and $E_p[v]=aE_p[u]+b$ for every lottery $p$.

Strict increase alone does not suffice. Take $X=\{x,y,z\}$ with utilities $0,1,2$, respectively. Let $p$ assign probability $1/2$ to each of $x$ and $z$, and let $q$ give $y$ with certainty. Then $E_p[u]=E_q[u]=1$. The strictly increasing, non-affine map $f(t)=t^3$ on $\mathbb R$ changes the utilities to $0,1,8$, giving $E_p[f\circ u]=4$ and $E_q[f\circ u]=1$. Thus $f\circ u$ ranks $p$ strictly above $q$ and does not represent the preference induced by $u$.

## Background

- [Expected utility is unique up to positive affine transformation](exists-pos-affine.md): the converse: representations are unique up to positive affine transformation.

## Sources

- A. Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press, Lecture 8 (Expected utility), section "The vNM utilities are unique up to positive affine transformation" (not read; unverified), <http://assets.press.princeton.edu/rubinstein/lecture8.pdf>
