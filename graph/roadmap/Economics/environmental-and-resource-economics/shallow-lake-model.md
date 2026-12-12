# Drift, paths and welfare in a shallow lake specification

For $n$ communities, total loading is $A=\sum_i a_i$. At nonnegative stock and loading,
normalized drift is $D(b,x,A)=A-bx+x^2/(1+x^2)$ for $b>0$, and dimensional drift is
$F(s,r,m,P,L)=L-sP+rP^2/(P^2+m^2)$ for $s,r,m>0$. If $P'(t)=F(s,r,m,P(t),L(t))$,
then $y(\tau)=P(m\tau/r)/m$ satisfies
$y'(rt/m)=F(s,r,m,P(t),L(t))/r=D(sm/r,P(t)/m,L(t)/r)$.
Time and derivatives are on $[0,\infty)$, with a right derivative at zero.

For $b>0$, a dynamic path starts at $x(0)=x_0\ge0$, has nonnegative stock and individual
loadings, and satisfies $x'(t)=D(b,x(t),A(t))$ at every $t\ge0$. A static state has
nonnegative stock and individual loadings and satisfies $D(b,x,A)=0$. Neither predicate
holds for $b\le0$.

For $c>0$, $x\ge0$ and $a_i>0$, community $i$'s welfare flow is $\log a_i-cx^2$.
Its discounted welfare is defined for $c,\rho>0$, nonnegative stock and loadings and
strictly positive own loading throughout $[0,\infty)$, when the discounted flow is
Lebesgue-integrable there. Its value is
$W_i=\int_0^\infty e^{-\rho t}(\log a_i(t)-cx(t)^2)\,dt$.
