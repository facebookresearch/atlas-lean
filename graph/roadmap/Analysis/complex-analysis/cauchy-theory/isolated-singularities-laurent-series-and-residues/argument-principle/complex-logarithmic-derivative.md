# Logarithmic derivative of a complex function

For $f:\mathbb C\to\mathbb C$, the *logarithmic derivative* of $f$ is the function
on $\mathbb C$ given by

$$
z\longmapsto \frac{f'(z)}{f(z)},
$$

where $f'(z)$ is the complex derivative of $f$ at $z$, taken to be $0$ where $f$
is not complex differentiable, and $w/0=0$ for every $w\in\mathbb C$.

## Remarks

Mathlib defines `logDeriv` for every function $\mathbb K\to\mathbb K'$ between
nontrivially normed fields, with $\mathbb K'$ a normed $\mathbb K$-algebra; this
page states the case $\mathbb K=\mathbb K'=\mathbb C$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §9.3, p. 147, immediately before (9.1).
- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=34), 14 May 2020, §10, Definition 13, printed p. 31 (the logarithmic derivative where the function does not vanish).
