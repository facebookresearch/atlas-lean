# Liouville's structure theorem for elementary antiderivatives

Let $(F,D)$ be a differential field of characteristic $0$ with field of constants $C_F=\ker D$, and let $a\in F$. Suppose that the equation $D y=a$ has a solution in some elementary differential extension field $E$ of $F$ with $C_E=C_F$. Then there are an integer $n\ge 0$, constants $c_1,\dots,c_n\in C_F$, nonzero elements $u_1,\dots,u_n\in F$ and an element $v\in F$ such that

$$
a=\sum_{i=1}^{n} c_i\,\frac{D u_i}{u_i}+D v .
$$

For $n=0$ the sum is empty and $a=Dv$. Here $D u_i/u_i$ is the logarithmic derivative of $u_i$, and an elementary differential extension field is one reached from $F$ by a finite tower of differential fields in which each field is obtained from the previous one by adjoining one element that is algebraic over it, or a logarithm or an exponential of an element of it ([definitions](differential-field-and-elementary-extension.md)).

**Proof route** (Rosenlicht, pp. 158–159).

- Let $F=F_0\subset F_1\subset\cdots\subset F_N=E$ be a tower of differential fields in which each $F_i=F_{i-1}(t_i)$ with $t_i$ algebraic over $F_{i-1}$, or a logarithm or an exponential of an element of $F_{i-1}$, and $a\in F_N$ has $Dy=a$ for some $y\in E$. Every $F_i$ has constant field $C_F$, since $C_F\subseteq C_{F_i}\subseteq C_E=C_F$; the three descent pages use this.
- Induction on $N$: for $N=0$ one takes $y\in F$, so $a=Dy$. For $N>0$ apply the induction hypothesis to the tower $F_1\subset\cdots\subset F_N$ over $F_1$, giving constants of $F_1$, which are the constants of $F$, and elements $u_i,v\in F_1=F(t_1)$.
- Pass from $F(t_1)$ to $F$ by cases: $t_1$ algebraic over $F$ (this includes a logarithm or an exponential that is algebraic) by the algebraic descent; $t_1$ transcendental over $F$ and a logarithm of an element of $F$ by the logarithmic descent; $t_1$ transcendental over $F$ and an exponential of an element of $F$ by the exponential descent.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [A Liouville representation descends through a logarithm](liouville-descent-through-a-logarithm.md)
- [A Liouville representation descends through an exponential](liouville-descent-through-an-exponential.md)
- [A Liouville representation descends through an algebraic element](liouville-descent-through-an-algebraic-element.md)

## Sources

- M. Rosenlicht, "Liouville's theorem on functions with elementary integrals," *Pacific J. Math.* 24 (1968), 153–161, <https://doi.org/10.2140/pjm.1968.24.153>, Theorem, pp. 157–158 (statement, with the display on p. 158) and pp. 158–159 (proof by induction on the length $N$ of the tower, with the case $N=0$ trivial).
