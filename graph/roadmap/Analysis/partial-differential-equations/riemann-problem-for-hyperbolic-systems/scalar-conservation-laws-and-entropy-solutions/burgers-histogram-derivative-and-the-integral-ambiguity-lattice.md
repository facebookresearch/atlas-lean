# Burgers histogram derivative and the integral ambiguity lattice

Let $u$ solve $u_t+(u^2/2)_x=0$ on a circle of length $L>0$. Near a
regular time $t_0$ suppose there are finitely many noninteracting
entropy shocks on $C^1$ curves and $u$ is $C^1$ up to each side of the
intervening pieces. Continuous joins are allowed. The unlabeled value
histogram $\rho_t=u(\cdot,t)_\#dx$ uses ordinary length, not probability
measure. Observe only its weak derivative $\sigma$ at $t_0$, defined by

$$
\int \eta\,d\sigma=
\left.\frac{d}{dt}\int \eta(u(x,t))\,dx\right|_{t=t_0}
\qquad (\eta\in C_c^\infty(\mathbb R)).
$$

The derivative is the sum, with multiplicities, of the following signed
measures, one for each shock with left trace $h$ and right trace $l < h$:

$$
D(h,l)=\mathbf 1_{(l,h)}(z)\,dz-\frac{h-l}{2}(\delta_l+\delta_h).
$$

The atoms of $\sigma$ are negative and their locations are exactly the
distinct trace values. Thus $\sigma=0$ precisely when there are no shocks.

Otherwise order the traces as $v_1 < \cdots < v_m$, with $m\ge 2$.
Write $q_k$ for the constant density between $v_k$ and $v_{k+1}$ and
$b_i=-2\sigma(\{v_i\})$. All compatible multisets of ordered pairs
are given by the finite set of nonnegative integer solutions
$N_{ij}$, counting jumps $v_j\to v_i$ for $i < j$, of

$$
\begin{aligned}
q_k &= \sum_{i\le k < j}N_{ij} &&(1\le k < m),\\
b_i &= \sum_{j < i}(v_i-v_j)N_{ji}+\sum_{j > i}(v_j-v_i)N_{ij}
    &&(1\le i\le m).
\end{aligned}
$$

Before imposing nonnegativity, put the integer changes to $N_{ij}$ in
the upper triangle of a skew-symmetric matrix $A$. The lattice of
changes preserving the data consists exactly of the matrices satisfying

$$
A\mathbf 1=0,\qquad Av=0,\qquad v=(v_1,\ldots,v_m)^{\mathsf T}.
$$

Let $r=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{v_i-v_1:1\le i\le m\}$.
The lattice has rank $\binom{m-r-1}{2}$, taken as zero if $m-r-1 < 2$.
On this fixed trace set, every multiset is uniquely determined by its
derivative if and only if $m\le r+2$. Even at positive rank, an individual
multiset can be unique under the nonnegativity constraints.

## Depends on

- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)
- [Rankine–Hugoniot speed for Burgers' equation](../../../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-rankine-hugoniot-iff.md)
- [Alternating multilinear maps](../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/alternating-multilinear-maps/vanishing-on-a-repeated-argument.md)

## Expansion

Separate the moving-interface calculation from recovery of the trace
values and multiplicities. Compute the lattice rank over the rationals
before testing nonnegativity on a given multiset.

## Sources

The derivative for general tests and the integer inverse problem are
derived here. The reference concerns the conservation law and the
quadratic entropy convention.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §12.1, (12.1.6)–(12.1.8), printed pp. 351–352 (not read; unverified), for the conservation law and shock speed, and (12.1.10)–(12.1.13), printed pp. 353–354 (not read; unverified), for the quadratic entropy jump calculation and inequality. Exercise 12.1.1, printed p. 353 (not read; unverified), concerns the sign check.
