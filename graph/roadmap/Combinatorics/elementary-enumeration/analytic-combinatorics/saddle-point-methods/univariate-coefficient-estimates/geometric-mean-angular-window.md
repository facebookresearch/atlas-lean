# Geometric-mean window for quadratic and cubic angular scales

**Lemma (Flajolet and Sedgewick, §VIII.5.1, p. 566, discussion of equation (55)).** Let $R_0$ be real and let $A,C:(R_0,\infty)\to(0,\infty)$ be functions. Suppose $C(r)^2/A(r)^3\to 0$ as $r\to\infty$. Define $\theta_0(r):=A(r)^{-1/4}C(r)^{-1/6}$, the geometric mean of $A(r)^{-1/2}$ and $C(r)^{-1/3}$. Then

$$
A(r)\theta_0(r)^2\to +\infty,\qquad C(r)\theta_0(r)^3\to 0
$$

as $r\to\infty$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, p. 566, discussion of equation (55)](https://ac.cs.princeton.edu/home/AC.pdf#page=580).
