# Estimates for Tychonoff's series

Let $\alpha>1$, let $g$ be the [flat function](derivative-bounds-for-a-flat-function.md) $g(t)=\exp(-t^{-\alpha})$ for $t>0$ and $g(t)=0$ for $t\le0$, and fix $\vartheta$ and $c>0$ as on that page. For $t>0$ and $x\in\mathbb R$ consider the series

$$
u(t,x)=\sum_{k=0}^\infty\frac{x^{2k}}{(2k)!}\,g^{(k)}(t).
$$

1. For all integers $j,l\ge0$ and all $R,T>0$ the series obtained by applying $\partial_t^j\partial_x^l$ to each term converges uniformly on $(0,T]\times[-R,R]$, and its sum tends to $0$ as $t\to0^+$, uniformly for $|x|\le R$.
2. For every $t>0$ and $x\in\mathbb R$, $|u(t,x)|\le\exp\bigl(x^2/(\vartheta t)-c\,t^{-\alpha}\bigr)$.

## Depends on

- [Derivative bounds for the flat function exp(−t^(−α))](derivative-bounds-for-a-flat-function.md)
- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)

## Proof depends on

- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Expansion

A good expansion bounds the ratio $(k+j)!/(2k-l)!$ by a constant times $2^k/k!$ and keeps the exponent $x^2/(\vartheta t)-c\,t^{-\alpha}$, which tends to $-\infty$ because $\alpha>1$.

## Sources

- The statement and its proof are derived here.
