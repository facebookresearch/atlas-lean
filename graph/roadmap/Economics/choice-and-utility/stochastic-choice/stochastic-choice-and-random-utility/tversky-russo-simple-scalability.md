# Tversky–Russo simple scalability theorem

Binary choice probabilities are a monotone function of the two alternatives' scale values exactly when they satisfy substitutability; such probabilities then obey strong stochastic transitivity.

**Setting.** $X$ is a countable set and $p:X\times X\to[0,1]$ satisfies $p(x,y)+p(y,x)=1$ and $p(x,x)=\tfrac12$. Simple scalability holds if there are $u:X\to\mathbb{R}$ and $F$ on $u(X)\times u(X)$, strictly increasing in its first and strictly decreasing in its second argument, with $p(x,y)=F(u(x),u(y))$. Substitutability holds if for all $x,y,z,w\in X$

$$
p(x,z)\ge p(y,z)\iff p(x,w)\ge p(y,w).
$$

**Theorem (Tversky and Russo 1969).** $p$ is simply scalable if and only if it satisfies substitutability. In that case $p$ satisfies strong stochastic transitivity.

**Proof.** Necessity: both sides of the equivalence say $u(x)\ge u(y)$. Sufficiency: $x\succsim y$ iff $p(x,z)\ge p(y,z)$ for some, equivalently every, $z$ is a weak order, and strict preference gives strict inequality for every $z$; countability yields a representing $u$. Set $F(u(x),u(y))=p(x,y)$, well defined because equal $u$-values give equal probabilities in both arguments, using $p(x,y)=1-p(y,x)$ for the second. For SST, $F(t,t)=\tfrac12$, so $p(x,y)\ge\tfrac12$ iff $u(x)\ge u(y)$, and monotonicity of $F$ gives $p(x,z)\ge\max\{p(x,y),p(y,z)\}$.

## Depends on

- [Random choice rule](random-choice-rule.md)
- [Weak, moderate and strong stochastic transitivity](stochastic-transitivity.md)

## Proof depends on

None.

## Sources

- [Substitutability and similarity in binary choices](https://doi.org/10.1016/0022-2496(69)90027-3) — Tversky, A. and Russo, J. E. (1969), Journal of Mathematical Psychology 6, 1–12.
