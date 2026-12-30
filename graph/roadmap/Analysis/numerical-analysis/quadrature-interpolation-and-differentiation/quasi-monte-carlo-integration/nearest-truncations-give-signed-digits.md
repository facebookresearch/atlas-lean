# Nearest truncations in base b have digits of size at most b/2

Let $b\ge2$ be an integer and let $z\in[0,1]$. Put $z_0=0$, and for $k\ge1$ let $z_k$ be the integer multiple of $b^{-(k-1)}$ that is nearest to $z$, the larger one in case of a tie. Then for every $k\ge1$

$$
0\le z_k\le1\qquad\text{and}\qquad|z-z_k|\le\tfrac12\,b^{-(k-1)},
$$

and for every $k\ge0$ there is an integer $a_k$ with

$$
z_{k+1}-z_k=a_kb^{-k},\qquad a_0\in\{0,1\},\qquad|a_k|\le\lfloor b/2\rfloor\quad(k\ge1).
$$

So $z=\sum_{k\ge0}a_kb^{-k}$ is an expansion of $z$ in base $b$ with signed digits.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion has a page for the multiple of $b^{-(k-1)}$ nearest to $z$, with the rule for ties, and one for the comparison of two successive roundings, which bounds the
digits for even and for odd $b$.

## Sources

- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §2, proof of Theorem 1, p. 4, for the use of signed digits in base $b$ and of the partial sums of such an expansion. The construction by nearest multiples and the statement above are derived here.
