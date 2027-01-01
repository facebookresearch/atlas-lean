# A quintic cutoff at both endpoints

Let $a<b$ and $0<4\delta<b-a$. Define $H$ on the real line by

$$
H(t)=\begin{cases}
0 & t\le 0,\\
10t^3-15t^4+6t^5 & 0<t<1,\\
1 & t\ge1.
\end{cases}
$$

Put

$$
\chi(x)=H\left(\frac{x-a}{\delta}-1\right)H\left(\frac{b-x}{\delta}-1\right).
$$

Then $0\le\chi\le1$ on $[a,b]$. It vanishes on $[a,a+\delta]$ and $[b-\delta,b]$ and equals one on $[a+2\delta,b-2\delta]$. For every complex polynomial $P$, the product $\chi P$ is twice continuously differentiable on $[a,b]$.

## Depends on

- [Polynomials in one variable](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Smoothness of locally polynomial maps](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md)
- [Gluing smooth functions on adjacent closed intervals](../../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/cont-diff-on-piecewise-icc.md)
- [Mean value theorem](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

Check the first two derivatives at both ends of the transition polynomial, then match the values and derivatives of the five polynomial pieces of $\chi P$.

## Sources

Derived here. For the density result see Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §5.4, Lemma 5.8, p. 156.
