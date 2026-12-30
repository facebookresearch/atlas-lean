# Geometric degrees by divisors of sections

Let $F$ be a field, $X$ a proper scheme over $F$ of dimension $n$, and $L_1,\dots,L_n$ line
bundles on $X$. For $0 \le d \le n$ write $Z_d(X)$ for the group of $d$-cycles, with integral
closed subschemes of dimension $d$ as free generators. Write

$$D_d(Z) = \deg\bigl(c_1(L_1)\cdots c_1(L_d) \mid Z\bigr)$$

for the geometric intersection number on $Z \in Z_d(X)$, with no line bundles in degree zero.
The following rules characterize these degrees:

1. $D_d$ is linear in the cycle $Z$.
2. For a closed point $z$ with residue field $\kappa(z)$ finite over $F$,
   $D_0([z]) = [\kappa(z):F]$.
3. Let $1 \le d \le n$ and let $Z \subseteq X$ be integral, closed and of dimension $d$.
   For every nonzero integer $m$ and every regular meromorphic section $s$ of
   $L_d^{\otimes m}|_Z$ (a nonzero rational section defined on a dense open subscheme),

    $$m D_d([Z]) = D_{d-1}(\operatorname{div}(s)).$$

    Here negative powers use the dual line bundle, and $\operatorname{div}(s)$ is the divisor
    cycle of $s$ on $Z$, viewed as a cycle on $X$.

## Depends on

- [Line bundle](../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md),
  [tensor powers](../not-yet-classified/line-bundle-task-contracts/power-functor.md) and
  [inverse line](../schemes-and-morphisms/projective-varieties-and-ample-line-systems/inverse-line.md),
  for the bundles whose sections enter the recursion
- [Principal scheme cycle](../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-cycle-geometry/principal-scheme-cycle.md),
  for orders of rational functions in local trivializations of a line bundle
- [Degree of a zero-cycle](../arakelov-geometry/adelic-metrics-and-heights/adelic-closed-cycle-heights/cycle-degree.md),
  for the residue-field convention in dimension zero
- [First Chern class operation](chow-groups-and-intersection-degrees/integral-chow-chern-models/first-chern.md),
  for the intersection with a line bundle on the algebraic side

## Proof depends on

- [Principal scheme cycle](../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-cycle-geometry/principal-scheme-cycle.md),
  for comparing the divisors obtained from different rational sections
- [Degree of a closed point](../arakelov-geometry/adelic-metrics-and-heights/adelic-closed-cycle-heights/closed-degree.md),
  for the initial value of the recursion

## Expansion

Chambert-Loir states the characterization without a proof in Remark (2.6). A breakdown should
construct the divisor cycle for a section on a possibly singular integral scheme, relate it to
the first Chern class operation for tensor powers, and separate verification of the rules for
intersection numbers from uniqueness under the rules.

## Sources

- A. Chambert-Loir, *Arakelov geometry, heights, equidistribution, and the Bogomolov conjecture*,
  Grenoble lecture notes, [arXiv:1904.05630v3](https://arxiv.org/abs/1904.05630v3) (2020),
  §2.1, p. 2 (cycle notation); footnote 1 to Theorem (2.5), p. 3 (sections);
  Remark (2.6), including (2.6.1), p. 4 (geometric degrees over a field).
