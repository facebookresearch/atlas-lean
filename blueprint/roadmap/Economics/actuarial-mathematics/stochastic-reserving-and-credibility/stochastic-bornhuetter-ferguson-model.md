# Stochastic Bornhuetter–Ferguson model

For accident years $i = 1, \dots, n$ and development years $k = 1, \dots, n+1$, let $S_{i,k}$ be the incremental claims amounts, with $S_{i,n+1}$ the tail beyond development year $n$, so that the ultimate claims are $U_i = S_{i,1} + \dots + S_{i,n+1}$; the amount known at the latest diagonal is $C_{i,n+1-i} = S_{i,1} + \dots + S_{i,n+1-i}$, and the outstanding reserve is $R_i = U_i - C_{i,n+1-i}$. The stochastic Bornhuetter–Ferguson model assumes:

- (BF1) all increments $S_{i,k}$ are independent;
- (BF2) there are unknown parameters $x_i$ and $y_k$ with $\mathbb E[S_{i,k}] = x_i y_k$ and $y_1 + \dots + y_{n+1} = 1$;
- (BF3) there are unknown constants $s_k^2$ with $\operatorname{Var}(S_{i,k}) = x_i s_k^2$.

Write $z_k = y_1 + \dots + y_k$ for the expected cumulative development pattern. Unlike Mack's chain-ladder model, increments of the same accident year are independent, and no sign is imposed on the $y_k$, so negative incremental amounts are allowed.

## Depends on

- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md): assumption (BF1).
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): assumptions (BF2)-(BF3).

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- T. Mack, "The prediction error of Bornhuetter/Ferguson", *ASTIN Bulletin* 38(1):87–103, 2008, <https://doi.org/10.2143/AST.38.1.2030404>, Sections 2–3, assumptions (BF1)–(BF3). The author's correction note (*ASTIN Bulletin* 38(2), 2008, <https://doi.org/10.2143/AST.38.2.2033358>) restores a missing square root in the first formula on printed page 99, an estimate entering the aggregate prediction error, which is not stated on this page.
