# Missing values from congruent lifted power sums

Let $p$ be prime, $a\ge1$ and $q=p^a$. Let $A$ be a commutative $\mathbb Z_{(p)}$-algebra torsion-free as an abelian group, with $K=A/pA$ a finite field of size $N$. Take lists $b_1,\ldots,b_N$ and $c_1,\ldots,c_N$ in $A$ such that the reductions of the $c_i$ list $K$ once each. Suppose $0\le h<q$ is an integer and

$$
\sum_{i=1}^N b_i^j-\sum_{i=1}^N c_i^j\in qA\qquad(1\le j\le h).
$$

If the reductions of the $b_i$ do not cover $K$, then at least $h+1$ elements of $K$ are missing from them. The two lists need not use the same lifts of shared residues.

## Depends on

- The ring $\mathbb Z_{(p)}$ consists of fractions of integers with denominator prime to $p$. In an algebra over this ring, congruence modulo $p^j$ means that the difference belongs to $p^j A$.
- [Power sums of a polynomial](../deep-power-sum-congruences/poly-power-sum.md) for products of monic linear factors.
- [Elementary symmetric functions of a polynomial](../deep-power-sum-congruences/poly-elem-symm.md) as signed coefficients from the leading end.

## Proof depends on

- [The prime power test for a divided-power ideal](../deep-power-sum-congruences/is-divided-power-ideal-iff-pow-prime-mem.md) applied to $pA$.
- [Power-sum congruences imply elementary symmetric congruences](../deep-power-sum-congruences/poly-elem-symm-sub-mem-of-poly-power-sum.md).
- For $1\le j<p^a$ the exponent of $p$ in $j$ is at most $a-1$. Degrees add for products of nonzero polynomials over a field.

## Expansion

Check the missing-value convention in the source. Compare the two full monic products modulo $p$ before cancelling one linear factor for each distinct residue attained. Count zero as a possible missing value.

## Sources

- Gary L. Mullen, Daqing Wan and Qiang Wang, *Value sets of polynomial maps over finite fields*, DOI 10.1093/qmath/has026, for the image bound. The comparison here is derived separately.
