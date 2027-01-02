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

- [The integral of a polynomial times an exponential on the unit interval](../real-functions/integration/integral-of-a-polynomial-times-an-exponential.md), for part 1 with the polynomial $x^s(1-x)^s$
- [Uniqueness of Padé approximants](uniqueness-of-pade-approximants.md), for part 2 with $f=\exp$ and $m=n=s$

## Expansion

The repeated integration by parts and the uniqueness have pages, linked above. It remains to compare the formula for $N_s$ and the remainder with the Padé approximations of the exponential function in the book credited below, with an exact theorem and page.

## Sources

The main result is derived here. The following source is credited for the subject only.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.3, on the Padé approximations of the exponential function (not read; unverified).
