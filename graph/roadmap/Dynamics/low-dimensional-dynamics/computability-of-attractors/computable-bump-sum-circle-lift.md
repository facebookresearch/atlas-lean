# A computable bump-sum lift with a prescribed fixed set

Let $K\subset(0,1)$ be nonempty and recursively compact, and suppose it contains no computable real number. Here recursively compact means compact with an algorithm that halts on a finite list of rational open intervals exactly when their union covers $K$, and a computable real is one that an algorithm approximates by rationals to error less than $2^{-n}$ on input any integer $n\ge0$. There exists a computable continuous nondecreasing map $F\colon[0,1]\to\mathbb R$ with $F(1)=F(0)+1$, $F(x)=x$ for $x\in K$, and $F(x)>x$ for $x\in[0,1]\setminus K$. Its quotient $T([x])=[F(x)]$ for $x\in[0,1]$ is a well-defined computable map of $S=\mathbb R/\mathbb Z$, where $[x]$ denotes the class modulo $\mathbb Z$.

The lift can be taken in the form

$$
F(x)=\tfrac12 g(x)+\sum_{i=2}^{\infty}2^{-i}\max\{x,\min\{2x-a_i,b_i\}\},
$$

where the rational pairs $(a_i,b_i)$, indexed by integers $i\ge2$, are returned by one algorithm on input $i$, satisfy $0<a_i<b_i<1$, and have $\bigcup_{i\ge2}(a_i,b_i)=(0,1)\setminus K$. For a rational $\varepsilon>0$ with $K\subset[\varepsilon,1-\varepsilon]$, the function $g$ is $\varepsilon$ on $[0,\varepsilon)$, $x$ on $[\varepsilon,1-\varepsilon]$, and $2x-(1-\varepsilon)$ on $(1-\varepsilon,1]$. A map is computable if a single algorithm, given an integer $n\ge0$ and oracle access to input approximations of error less than $2^{-m}$ for each requested integer $m\ge0$, returns an output approximation of error less than $2^{-n}$. Approximations use rational numbers on the line and rational classes on the circle, with circle distance $d([x],[y])=\min_{k\in\mathbb Z}|x-y-k|$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Galatolo, M. Hoyrup and C. Rojas, "Dynamics and abstract computability: computing invariant measures", Discrete and Continuous Dynamical Systems 29 (2011), no. 1, 193–212, doi:10.3934/dcds.2011.29.193; arXiv:0903.2385v2, Section 5.1, construction preceding Proposition 5.1.1, pp. 19–20.
