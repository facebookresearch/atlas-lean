# Duplicating grant witnesses leaves the eligible bag unchanged

A second witness to an already true eligibility test contributes no new observation. Equality here holds for the entire bag, not just its size or sum.

For every finite observation bag $M$, time $t$, purpose $p$ and finite grant bags $G,H$, assume that for every unit $a$ occurring in $M$, $A_G(a,t,p)\iff A_H(a,t,p)$. Then

$$
 E(M,G,t,p)=E(M,H,t,p).
$$

In particular this holds for all $t,p$ when $H$ is formed by adding any number of copies of grants already in $G$. No uniqueness of grants or of observation values is required.

## Proof idea

Compare multiplicities at each observation. Outside the input support both are zero; inside it both filters make the same choice between zero and the original multiplicity. Adding existing grants does not create a new existential witness where there was none. This proves bag equality before any deterministic summary is applied.

## Failure without the hypothesis

A grant for a different purpose is not a duplicate witness for the current purpose. With one observation for a unit and no eligible grant, adding its first matching grant changes the output from empty to a singleton. Nor may the observation bag be doubled along with the grant bag: an eligible observation then has twice its former multiplicity.

## Depends on

- [An eligible bag of observations](eligible-observation-bag.md)

## Proof depends on

- [An eligible bag of observations](eligible-observation-bag.md)

## Sources

- [PostgreSQL 16, §9.23.1, `EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html): existence, including the explicit multiple-match example. The result is the pointwise consequence for a fixed outer bag.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definitions 3.1–3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): a bag is determined by its tuple multiplicities.
