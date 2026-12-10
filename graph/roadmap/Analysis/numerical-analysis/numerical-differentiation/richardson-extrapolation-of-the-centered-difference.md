# Richardson extrapolation of the centered difference quotient

Let $h_0>0$, let $f:\mathbb R\to\mathbb R$ be five times continuously differentiable on $[x-2h_0,x+2h_0]$, and write $D(t)=(f(x+t)-f(x-t))/(2t)$. There is a constant $C\ge 0$ such that for every $0<h\le h_0$,

$$\left|f'(x)-\frac{4D(h)-D(2h)}{3}\right|\le C h^4.$$

## Related topics

- [Error of the centered difference quotient](centered-difference-quotient-error.md): the $h^2$ remainder under three continuous derivatives.

## Sources

- Source for the first approximation and its order: Doron Levy, *Introduction to Numerical Analysis*, University of Maryland, 4 January 2021, §5.4, (5.18)–(5.21), <https://www.math.umd.edu/~dlevy/resources/notes.pdf>. The positive mesh bound and finite-smoothness, closed-interval estimate are the formulation used here.
