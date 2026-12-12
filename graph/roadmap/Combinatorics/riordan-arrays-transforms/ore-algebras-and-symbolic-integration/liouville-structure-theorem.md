# Liouville's structure theorem for elementary antiderivatives

Let $(F,D)$ be a differential field of characteristic $0$ with field of constants $C_F=\ker D$, and let $a\in F$. Suppose that the equation $D y=a$ has a solution in some elementary differential extension field $E$ of $F$ with $C_E=C_F$. Then there are an integer $n\ge 0$, constants $c_1,\dots,c_n\in C_F$, nonzero elements $u_1,\dots,u_n\in F$ and an element $v\in F$ such that

$$
a=\sum_{i=1}^{n} c_i\,\frac{D u_i}{u_i}+D v .
$$

For $n=0$ the sum is empty and $a=Dv$. Here $D u_i/u_i$ is the logarithmic derivative of $u_i$, and an elementary differential extension field is one reached from $F$ by a finite tower of differential fields in which each field is obtained from the previous one by adjoining one element that is algebraic over it, or a logarithm or an exponential of an element of it ([definitions](differential-field-and-elementary-extension.md)).

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [A Liouville representation descends through a logarithm](liouville-descent-through-a-logarithm.md)
- [A Liouville representation descends through an exponential](liouville-descent-through-an-exponential.md)
- [A Liouville representation descends through an algebraic element](liouville-descent-through-an-algebraic-element.md)

## Sources

- M. Rosenlicht, "Liouville's theorem on functions with elementary integrals," *Pacific J. Math.* 24 (1968), 153–161, <https://doi.org/10.2140/pjm.1968.24.153>, Theorem, p. 157 (statement) and pp. 158–159 (proof by induction on the length $N$ of the tower, with the case $N=0$ trivial).
