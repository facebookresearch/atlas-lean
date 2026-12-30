# Diagonal Padé approximants of the exponential function

For an integer $s\ge0$ put

$$
N_s(z)=\sum_{k=0}^s\frac{(2s-k)!\,s!}{(2s)!\,k!\,(s-k)!}\,z^k .
$$

1. For every $z\in\mathbb C$,

$$
e^zN_s(-z)-N_s(z)=\frac{(-1)^s}{(2s)!}\,z^{2s+1}\int_0^1x^s(1-x)^se^{zx}\,dx .
$$

2. Let $P$ and $Q$ be complex polynomials of degree at most $s$ with $Q(0)\ne0$ and $P(z)/Q(z)-e^z=O(z^{2s+1})$ as $z\to0$. Then $P(z)N_s(-z)=Q(z)N_s(z)$ for every $z$.

Since $N_s(0)=1$, part 1 shows that $N_s(z)/N_s(-z)-e^z=O(z^{2s+1})$ as $z\to0$, and part 2 says that $N_s(z)/N_s(-z)$ is the only rational function with these degree bounds and this order of contact. It is the *$(s,s)$ Padé approximant* of the exponential function. For example $N_1(z)=1+z/2$ and $N_2(z)=1+z/2+z^2/12$.

## Depends on

None.

## Proof depends on

- [Integral of a derivative on an ordered interval](../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the product of $e^{zx}$ with a polynomial in $x$ on $[0,1]$.

## Expansion

A good expansion:

- checks the formula for $N_s$ and the remainder against the Padé approximations of the exponential function in the book credited below, with an exact theorem and page;
- gives a page to the repeated integration by parts of $x^s(1-x)^se^{zx}$ over $[0,1]$;
- gives a page to the uniqueness in part 2, which holds for a general power series in place of the exponential function.

## Sources

The main result is derived here. The following source is credited for the subject only.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.3, on the Padé approximations of the exponential function (not read; unverified).
