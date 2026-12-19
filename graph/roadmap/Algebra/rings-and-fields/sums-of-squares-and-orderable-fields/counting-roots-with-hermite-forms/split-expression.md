# The Hermite form as a sum over the roots of a split polynomial

Let $K$ be a field and let $f=\prod_{r=1}^s(X-x_r)^{a_r}\in K[X]$ be monic of degree $d$, with $x_r\in K$ and $a_r\in\mathbb N$. For a weight $g\in K[X]$, put $L_x(T)=\sum_{j=0}^{d-1}x^jT_j$. Then

$$H(f,g)(T)=\sum_{r=1}^s a_r\,g(x_r)\,L_{x_r}(T)^2.$$

The $a_r$ are interpreted in $K$. Repeating a root in the displayed factorization simply gives repeated summands for its linear form. This polynomial identity does not identify the trace with an unweighted count of distinct roots.

## Depends on

- [The Hermite form of a monic polynomial with a weight](weighted-form.md)
- [Traces of a polynomial evaluated on a split companion matrix](companion-traces.md)

## Proof depends on

- [Traces of a polynomial evaluated on a split companion matrix](companion-traces.md)
- [The Hermite form of a monic polynomial with a weight](weighted-form.md)

## Expansion

Apply the companion trace identity to the weighted powers and collect the resulting squares as in Schweighofer, Proposition 1.6.4, p. 26.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Proposition 1.6.4 and its proof, printed p. 26.
