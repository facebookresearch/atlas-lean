# A marginal-value test for dissaving in Huggett's model

Consider the income-fluctuation problem with discount factor $0<\beta<1$, gross return $R=1+r>0$, unit wage, period utility $u(c)=c^{1-\sigma}/(1-\sigma)$ for $c>0$ and $\sigma>1$, and a borrowing floor $\underline a<0$. Let $S=\{y_L,y_H\}$ with $0<y_L<y_H$, and let $\Pi(y,z)$ be the probability of next income $z$ given current income $y$. Assume $R\underline a+y_L>\underline a$. Write $V(a,y)$ for the optimal discounted value from current assets $a\ge\underline a$ and income $y\in S$, $V_a$ for its derivative in assets, and $g_y(a)$ for the optimal choice of next-period assets. Fix $y\in S$ and a real number $a_0>\underline a$. If

$$
V_a(a,y)>\beta R\sum_{z\in S}\Pi(y,z)V_a(a,z)
$$

for every $a>a_0$, then $g_y(a)<a$ for every $a>a_0$.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)

## Proof depends on

- [Optimal savings policy and borrowing-constrained Euler inequality](borrowing-constrained-euler-inequality-and-policy.md)

## Sources

- Mark Huggett, "The risk-free rate in heterogeneous-agent incomplete-insurance economies", Journal of Economic Dynamics and Control 17(5–6):953–969 (1993), doi:10.1016/0165-1889(93)90024-M; December 1990 version, Faculty Working Paper No. 90-1712, Appendix, proof of Theorem 3, Lemma 2, p. 14.
