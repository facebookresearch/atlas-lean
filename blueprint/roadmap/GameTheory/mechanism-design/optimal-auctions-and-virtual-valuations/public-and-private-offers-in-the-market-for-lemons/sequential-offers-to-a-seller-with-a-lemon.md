# Sequential offers to a seller with a lemon

A seller owns one unit whose quality $q$ is her private information, uniform on $[\underline q_1, 1]$ with $\underline q_1 < 1$; her cost is $c(q)$ and the common value to buyers is $v(q)$, where $c$ is positive, strictly increasing and twice differentiable with bounded derivatives, $v$ is positive, increasing and continuously differentiable with $v' > 0$, and $v(q) - c(q) > 0$ for all $q$. In periods $n = 1, 2, \dots$, buyer $n$ (one per period) makes an offer $p_n$, which the seller accepts or rejects; on acceptance in period $n$ the seller gets $\delta^{n-1}(p_n - c(q))$ and buyer $n$ gets $v(q) - p_n$, and otherwise the next buyer offers. With $M = \max\{\max|c'|, \sup|c''|, \max|v'|\}$ and $m_{v'} = \min|v'|$, assume

$$
\delta > \bar\delta := 1 - \frac{m_{v'}}{3M}.
$$

Offers are *public* if each buyer observes all previous offers and *private* if he observes none; the solution concept is perfect Bayesian equilibrium. For $q$ such that it exists, let $f(q) \in [\underline q_1, q)$ be the $x$ with $c(q) = \frac{1}{q - x} \int_x^q v(t)\, dt$, and define $q_0 = 1$, $q_{k+1} = f(q_k)$ while $f(q_k) \ge \underline q_1$; $q_K$ is the last term.

## Depends on

None.

## Proof depends on

None.

## Sources

- Johannes Hörner and Nicolas Vieille, "Public vs. Private Offers in the Market for Lemons", Econometrica 77(1) (2009), 29–69, doi:10.3982/ECTA6917, Section 2 and Section 3.1 (pp. 31–34).
