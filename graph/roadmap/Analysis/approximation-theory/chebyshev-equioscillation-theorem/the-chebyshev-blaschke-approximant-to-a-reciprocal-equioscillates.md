# The Chebyshev–Blaschke approximant to 1/(a − x) equioscillates on [−1, 1]

Fix a real $a>1$ and an integer $m\ge0$. Put $d=(a+\sqrt{a^2-1})^{-1}\in(0,1)$ and $E_m=d^m/(a^2-1)>0$. With the first-kind Chebyshev polynomials $T_j$ for integer $j$ ($T_{-1}=T_1$), let

$$
W_m=T_{m+1}-2dT_m+d^2T_{m-1},\qquad q_m=1-\frac{E_m}{2d}W_m .
$$

Then $q_m(a)=0$, so $q_m=(a-X)P_m$ for a unique real polynomial $P_m$ of degree at most $m$. Let $f\colon\mathbb R\to\mathbb R$ be any function with $f(x)=1/(a-x)$ for $x\ne a$. Then $e=f-P_m$ satisfies, for $0\le\theta\le\pi$,

$$
e(\cos\theta)=E_m\cos\bigl((m+1)\theta+2\alpha(\theta)\bigr),\qquad \alpha(\theta)=-\operatorname{Im}\operatorname{Log}\bigl(1-de^{i\theta}\bigr),
$$

with $\alpha$ continuous and $\alpha(0)=\alpha(\pi)=0$. Hence $|e(x)|\le E_m$ for every $x\in[-1,1]$, and $P_m$ [equioscillates](equioscillates.md) against $f$ on $[-1,1]$ with amplitude $E_m$ and sign $(-1)^{m+1}$ at $m+2$ points $-1=x_0<x_1<\dots<x_{m+1}=1$.

## Depends on

- [Cosine of a multiple angle via Chebyshev polynomials](../../../Algebra/orthogonal-polynomials/cosine-of-a-multiple-angle-via-chebyshev-polynom/statement.md)
- [Equioscillation of a polynomial approximation](equioscillates.md)
- [Principal logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md)

## Proof depends on

- [The Chebyshev recurrence](../../../Algebra/orthogonal-polynomials/the-chebyshev-recurrence/statement.md): evaluated at $a$: $T_j(a)=(d^{-j}+d^j)/2$ by induction in both directions, since $d^{-1}+d=2a$; also $\deg T_j\le|j|$.
- [The factor theorem for a linear polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md): $q_m(a)=0$ gives the factor $X-a$.
- [Natural degree of a product](../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md): $\deg q_m\le m+1$ gives $\deg P_m\le m$.
- [Complex exponential in real coordinates](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): Euler's formula and conjugation of $e^{i\theta}$.
- [Sum of squares of complex sine and cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md): $|e^{i\theta}|=1$, so $\overline{z}=1/z$ for $z=e^{i\theta}$, and $T_j(\cos\theta)=\cos(j\theta)=(z^j+z^{-j})/2$ by the statement dependency.
- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): $|1-de^{i\theta}|$ and $\operatorname{Re}(1-de^{i\theta})\ge1-d>0$.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): $\operatorname{Log}$ is holomorphic on the slit plane, which contains $1-de^{i\theta}$.
- [A function with a derivative at a point is continuous there](../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md): so $\alpha$ is continuous.
- [Exponential of the principal logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/exponential-of-the-principal-logarithm.md): $1-de^{i\theta}=|1-de^{i\theta}|e^{-i\alpha(\theta)}$.
- [Intermediate value theorem](../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the phase $(m+1)\theta+2\alpha(\theta)$ takes every value $k\pi$, $0\le k\le m+1$.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the first time it takes each value exists, which orders the points.
- The cosine is strictly decreasing on $[0,\pi]$, with $\cos0=1$ and $\cos\pi=-1$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
