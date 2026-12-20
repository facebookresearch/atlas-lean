# Bounds on higher derivatives

Over a nontrivially normed field let $B:E×F→G$ be continuous bilinear between normed spaces. Suppose $f:D→E$ and $g:D→F$ on a normed space $D$ are of class $C^N$. For every natural $n≤N$ and point $x$, the norm of the $n$th derivative of $y↦B(f(y),g(y))$ at $x$ is at most $‖B‖∑_{i=0}^n\binom ni‖D^if(x)‖‖D^{n-i}g(x)‖$. Here $D^i$ denotes the iterated Fréchet derivative.

## Idea

Each of the differentiation steps can act on either input of the bilinear map. The binomial coefficient counts the choices with a given number of steps on the first input.

## Statements

- [A binomial bound for a bilinear combination](a-binomial-bound-for-a-bilinear-combination.md) (`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`)
