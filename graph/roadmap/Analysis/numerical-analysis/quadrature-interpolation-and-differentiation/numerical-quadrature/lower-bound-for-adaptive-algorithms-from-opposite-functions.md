# A deterministic adaptive algorithm cannot beat $\sup|S(f)|$ over the functions of a symmetric class that vanish at the nodes it takes on zero data

Let $X$ be a set, let $F$ be a set of real functions on $X$ with $-f\in F$ whenever $f\in F$, and let $S:F\to\mathbb R$ satisfy $S(-f)=-S(f)$. Fix an integer $N\ge0$. A *deterministic algorithm using at most $N$ point values* consists of rules, defined on all real value histories $(y_1,\dots,y_k)\in\mathbb R^k$ with $0\le k<N$ (whether or not some $f\in F$ produces them), that decide whether to stop and otherwise choose the next point $x_{k+1}\in X$, together with an output map from all finite real value histories to $\mathbb R$; it stops after at most $N$ values. Run on $f\in F$ it observes $y_k=f(x_k)$ and returns $A(f)$. Its *worst-case error* is $e(A)=\sup_{f\in F}|S(f)-A(f)|\in[0,\infty]$. The points may be chosen adaptively and the output may be any function of the data.

Let $z_1,\dots,z_n$ ($0\le n\le N$) be the points that $A$ observes when every observed value is $0$. Then

$$e(A)\ \ge\ \sup\{|S(f)|:\ f\in F,\ f(z_1)=\dots=f(z_n)=0\},$$

the supremum of the empty set being $0$.

## Depends on

- Real functions on a set (plain text).

## Proof depends on

- The bound $\max(|s-a|,|s+a|)\ge|s|$ for real $s,a$, from the triangle inequality (plain text).

## Expansion

- Formalize the lower bound for deterministic adaptive algorithms from a pair of opposite functions.

## Sources

- The result is derived here.
