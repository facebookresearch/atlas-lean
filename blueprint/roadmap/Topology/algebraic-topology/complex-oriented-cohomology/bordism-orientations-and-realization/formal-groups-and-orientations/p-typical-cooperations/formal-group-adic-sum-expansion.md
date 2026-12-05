# The formal-group sum coordinates of an invertible series

Let $R$ be a commutative ring and $F/R$ a one-dimensional commutative
formal group law. For every series $a(x)\in xR[[x]]$ whose linear
coefficient is a unit, there is a unique sequence $(c_m)_{m\geq1}$ in $R$
such that

$$a(x)=\mathop{\sum}_{m\geq1}{}^F c_mx^m.$$

Here $c_1$ is the linear coefficient of $a$. The sum uses $F$ and is
defined coefficientwise: only finitely many indices affect each degree.

## Proof sketch

Take $c_1=[x]a(x)$. If the finite $F$-sum $s_{m-1}$ of the chosen terms
agrees with $a$ modulo $x^m$, set $c_m=[x^m](a-s_{m-1})$ using ordinary
series subtraction. Every term of $F(u,v)-u-v$ contains both $u$ and $v$,
since $F(u,0)=u$ and $F(0,v)=v$. Thus $F(s_{m-1},c_mx^m)$ agrees with
$s_{m-1}+c_mx^m$ modulo $x^{m+1}$, making it agree with $a$ through
degree $m$. Induction constructs the sum coefficientwise and forces
each $c_m$. This uses no division or formal-group inverse.

A zero-constant series with unit linear coefficient defines an isomorphism
to the law obtained by transporting $F$ along its compositional inverse,
so this is the coordinate expansion used in the cited isomorphism proof.

## Depends on

- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/commutative-formal-group-law.md)
- [Isomorphism of formal group laws](../../../../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-iso.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, The unique F-sum coordinate expansion in the proof of Lemma A2.1.26, p. 350.
