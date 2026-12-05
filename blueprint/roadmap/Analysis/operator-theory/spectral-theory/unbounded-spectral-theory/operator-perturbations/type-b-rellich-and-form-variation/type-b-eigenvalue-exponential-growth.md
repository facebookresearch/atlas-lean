# Type(B) eigenvalues obey a two-sided shifted exponential estimate

Let $[s,t]\subset U\cap\mathbb R$ be a closed interval and let $q_z$ and $A(z)$ be a
type (a)/type (B) pair on a nonzero complex Hilbert space $H$ on an open set
$U\subset\mathbb C$. Assume $q_x$ is Hermitian for real $x$ near $[s,t]$. Let $Q_0$ be
the complete form space at a reference point of $[s,t]$. On an open complex
neighborhood $V\subset U$ of $[s,t]$, assume $\lambda:V\to\mathbb C$ and
$\phi:V\to Q_0$ are holomorphic, with $\phi(z)\in D(A(z))$ and
$A(z)\phi(z)=\lambda(z)\phi(z)$ for all $z\in V$. For each $x\in[s,t]$ suppose
$\|\phi(x)\|_H=1$ and $\lambda(x)$ is an isolated eigenvalue of finite multiplicity.

Let $c,C\ge 0$. Assume $\lambda(x)+c\ge 0$ and
$|\lambda'(x)|\le C(\lambda(x)+c)$ for $x\in[s,t]$. For all $a,b\in[s,t]$,

$$
e^{-C|b-a|}(\lambda(a)+c)\le \lambda(b)+c\le e^{C|b-a|}(\lambda(a)+c),
\qquad
|\lambda(b)-\lambda(a)|\le(\lambda(a)+c)(e^{C|b-a|}-1).
$$

If $C=0$, then $\lambda$ is constant on $[s,t]$. In particular, when $[s,t]\subseteq J$
for a compact interval $J\subset U\cap\mathbb R$ on which the form-energy control
applies (with $q_x$ Hermitian for real $x$ near $J$), its constants supply the two
inequalities on $[s,t]$, even if $[s,t]$ meets one or both endpoints of $J$.

## Proof sketch

On $[s,t]$, $\lambda$ is real and continuously differentiable. Put $w=\lambda+c\ge 0$.
For $a\le b$, integrate $w'\le Cw$ from $a$ to each $x\in[a,b]$ and apply integral
Gronwall after translating the interval to get $w(b)\le e^{C(b-a)}w(a)$. For $b\le a$,
apply the same argument to the reflected path $r\mapsto w(a-r)$, using $-w'\le Cw$.
Exchanging $a$ and $b$ gives the lower bound. If $w(b)\ge w(a)$, subtract $w(a)$
from the upper bound; otherwise use the lower bound and $1-e^{-d}\le e^d-1$ for
$d=C|b-a|\ge 0$. Both bounds remain valid for $C=0$ without division by $C$.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)
- [A compact real parameter interval admits uniform shifted form-energy control](compact-parameter-form-energy-control.md)
- [Type(B) form-holomorphic eigenbranches satisfy a uniform relative growth bound](type-b-relative-eigenvalue-growth.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Gronwall inequality in integral form](../../../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Affine scaling of an oriented interval integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/affine-scaling-of-an-interval-integral.md)
- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected second edition (1980), Classics in Mathematics, Springer, 1995 — [online edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII Theorem 4.21 and (4.54)–(4.57), pp. 407–408. The reference-point display (4.55) assumes a positive derivative-bound constant; the two-point bounds, including $C=0$, follow from the differential inequality on the comparison interval.
