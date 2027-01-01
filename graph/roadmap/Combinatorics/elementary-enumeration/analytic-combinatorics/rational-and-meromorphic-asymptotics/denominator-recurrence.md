# Denominator recurrence for a rational generating function

Let $A,B\in\mathbb C[z]$ with $B(0)\ne0$. Write $d=\deg B$ and $b_j=[z^j]B(z)$. For each nonnegative integer $k$, let $u_k$ be the coefficient of $z^k$ in the Taylor expansion of $f=A/B$ at zero, so $u_k=f^{(k)}(0)/k!$. For every integer $n>\deg A$,

$$
\sum_{j=0}^{\min(d,n)} b_j\,u_{n-j}=0.
$$

The recurrence does not require $A$ and $B$ to be relatively prime. It also holds for $A=0$, with the convention $\deg 0=0$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§IV.5.1, p. 255, the coefficient calculation and unnumbered recurrence immediately before Theorem IV.9](https://ac.cs.princeton.edu/home/AC.pdf).
