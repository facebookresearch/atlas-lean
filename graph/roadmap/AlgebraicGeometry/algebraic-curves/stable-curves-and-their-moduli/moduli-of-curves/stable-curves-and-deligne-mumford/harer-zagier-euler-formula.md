# Harer–Zagier formula for smooth marked curves

For integers $g,n\ge 0$ with $2g-2+n>0$, let $\chi_{g,n}$ denote the orbifold
Euler characteristic of the open complex moduli stack $\mathcal M_{g,n}$ of
smooth connected projective curves of genus $g$ with $n$ ordered distinct
marks. Use the Bernoulli numbers defined by

$$
\frac{t}{e^t-1}=\sum_{j\ge 0}B_j\frac{t^j}{j!},
$$

and let $\zeta$ be the meromorphic continuation of the Riemann zeta function.
The one-point value in positive genus is

$$
\chi_{g,1}=\zeta(1-2g)=-\frac{B_{2g}}{2g}\qquad(g\ge 1).
$$

The formula over the entire stable range is

$$
\chi_{g,n}=
\begin{cases}
(-1)^{n-3}(n-3)! & g=0,\ n\ge 3,\\[4pt]
\displaystyle\frac{\zeta(1-2g)}{2-2g}=\frac{B_{2g}}{2g(2g-2)} & g\ge 2,\ n=0,\\[6pt]
\displaystyle(-1)^n\frac{(2g+n-3)!}{(2g-2)!}\frac{B_{2g}}{2g} & g\ge 1,\ n\ge 1.
\end{cases}
$$

In genus zero this is also the ordinary Euler characteristic. In genus one
with one mark it is $-B_2/2=-1/12$, with the order-two generic stabilizer
retained.

## Depends on

- [Virtual Euler characteristic of the open moduli stack](virtual-euler-characteristic-of-open-moduli.md)

## Proof depends on

- [Harer's one-face cell sum](one-face-orbicell-sum.md)
- [The Harer–Zagier polynomial as a Gaussian matrix moment](harer-zagier-gaussian-moment.md)
- [Fixed-genus Harer–Zagier series for linear chord diagrams](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/chord-series-eq-chord-formula.md)
- [Multiplicativity under the forgetful fibration](forgetful-orbifold-euler-recurrence.md)
- [The three-pointed sphere and triviality of genus-zero stabilizers](genus-zero-base-cases-mbar-0-3-0-4-0-5.md)
- [Stabilizers on the one-pointed genus-one stack](genus-one-moduli-stack-mbar-1-1.md)

## Expansion

For each $g\ge 1$, the one-point calculation still needs a counting identity
relating two different families. The [Gaussian moment](harer-zagier-gaussian-moment.md)
uses $c_g(m)$, the number of all genus-$g$ pairings of the numbered sides of
an oriented $2m$-gon. The [orbicell sum](one-face-orbicell-sum.md) uses
$d_g(k)$, counting only pairings of $2k$ sides for which every vertex cycle
has length at least three.

For $2g\le k\le 6g-3$ and $m\ge k$, the missing step is to count the
$m$-edge maps that reduce to each $k$-edge core when leaves are pruned and
vertices of valence two are suppressed. The count must include the choices
of attached trees, edge subdivisions and roots, even when the root disappears
during pruning. The identity must relate the $2m$ possible starting sides
before reduction to the $2k$ on the core and account for automorphisms, so
that the unrestricted chord series yields the weights $d_g(k)/(2k)$ needed
in the alternating cell sum.

## Sources

- J. Harer and D. Zagier, [*The Euler characteristic of the moduli space of curves*](https://doi.org/10.1007/BF01390325), Invent. Math. 85 (1986), Main Theorem (not read; unverified).
- R. C. Penner, [*Perturbative series and the moduli space of Riemann surfaces*](https://doi.org/10.4310/jdg/1214441648), J. Differential Geom. 27 (1988), §5 (not read; unverified).
- [Mathlib, `riemannZeta_neg_nat_eq_bernoulli`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/HurwitzZetaValues.lean#L249), for the zeta value at the negative integer $-(2g-1)$.
