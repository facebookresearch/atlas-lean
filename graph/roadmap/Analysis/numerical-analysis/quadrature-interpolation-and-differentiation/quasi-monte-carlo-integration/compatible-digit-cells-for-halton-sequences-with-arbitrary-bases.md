# Compatible digit cells for Halton sequences with arbitrary bases

Let $d\ge1$ be an integer and let $b_1,\ldots,b_d\ge2$ be integers, not necessarily coprime or distinct.
Use the [Halton sequence](halton-sequence.md) with $x_{ij}=\phi_{b_j}(i-1)$ for $i\ge1$,
where $\phi_b$ is the radical inverse in base $b$.

Fix nonnegative integer depths $a_1,\ldots,a_d$, put $m_j=b_j^{a_j}$ and let
$L=\operatorname{lcm}(m_1,\ldots,m_d)$. For integers $0\le\ell_j< m_j$, consider the cell

$$
C_\ell=\prod_{j=1}^d\left[\frac{\ell_j}{m_j},\frac{\ell_j+1}{m_j}\right).
$$

Reverse exactly $a_j$ digits of $\ell_j$ in base $b_j$, padding on the left with zeros first.
In other words, for digits $0\le c_{jq}< b_j$ write

$$
\ell_j=\sum_{q=0}^{a_j-1}c_{jq}b_j^{a_j-1-q},\qquad
r_j=\sum_{q=0}^{a_j-1}c_{jq}b_j^q.
$$

At depth zero both sums are empty and $r_j=0$ modulo $1$.

The point $x_i$ lies in $C_\ell$ exactly when $i-1\equiv r_j\pmod{m_j}$ for every $j$.
The cell is visited if and only if the residues are compatible:

$$
r_j\equiv r_k\pmod{\gcd(m_j,m_k)}\qquad(1\le j< k\le d).
$$

The finite set of compatible cells is in bijection with the $L$ residue classes of $i-1$
modulo $L$. Every block of $L$ consecutive points contains exactly one point in each of
these cells and none in any other cell. If all depths are zero, there is just one cell,
$[0,1)^d$, and $L=1$.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Radical inverse and the van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Chinese remainders for a finite family of residue rings](../../../../NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/power-free-integers/chinese-remainders-for-residue-rings.md), for distinct prime powers in the factorization of $L$
- [The universal property of a finite least common multiple](../../../../Algebra/divisibility-and-gcd/the-universal-property-of-a-finite-least-common/statement.md)

## Expansion

Separate the single-coordinate digit test from simultaneous compatibility. For repeated bases
compare the common prefix of the two fractional digit strings, even when their lengths differ.

## Related topics

- [Consecutive Halton points fill elementary boxes evenly](consecutive-halton-points-in-elementary-boxes.md) assumes pairwise coprime bases.
- [Counting Halton points in boxes aligned with the bases](halton-points-in-boxes-with-rational-corners.md) uses the same coprimality assumption.

## Sources

The compatibility test, bijection and block count are derived here from the linked definition
of the Halton sequence. The indices start at one and the radical inverse uses terminating digits.
