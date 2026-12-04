# The base-p wreath subgroup has prime-to-p index

Let W_0=1 on one letter and W_(i+1)=W_i^p semidirect Sigma_p, acting on p blocks of p^i letters. For m=Σ_i a_i p^i with0≤a_i<p, the blockwise subgroup

$$
G_m=\prod_i W_i^{a_i}\le\Sigma_m
$$

has index prime to p and therefore contains a Sylow p-subgroup of Sigma_m.

## Proof sketch

The block action embeds each wreath group faithfully. Its order satisfies |W_(i+1)|=|W_i|^p p!, so its p-valuation is recursively e_(i+1)=p e_i+1 and hence e_i=(p^i−1)/(p−1). The product subgroup has p-valuation Σ_i a_i e_i, equal to nu_p(m!) by the factorial recurrence. Its index is therefore prime to p. A Sylow subgroup of G_m has the full p-power order dividing |Sigma_m|, so it is also Sylow in Sigma_m. This corrects the cited proof's phrase'Sylow subgroup of G': the needed ambient group is Sigma_m.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../../../../../../GroupTheory/sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)
- [Finite groups have subgroups of every prime-power order dividing their order (Sylow existence)](../../../../../../GroupTheory/sylow-and-hall-subgroups/sylow-existence.md)

## Proof depends on

- [The factorial valuation recurrence used for block subgroups](factorial-p-valuation-recurrence.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proof of Proposition 3.9,p. 338 (arXiv v2 proof of Proposition 3.17), the explicit base-p block group used there.
