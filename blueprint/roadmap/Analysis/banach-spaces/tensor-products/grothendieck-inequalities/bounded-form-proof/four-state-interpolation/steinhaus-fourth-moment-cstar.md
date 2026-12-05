# The row-column fourth moment of Steinhaus sums

For x_1,...,x_n in a complex C*-algebra and independent uniform unit-circle variables s_i, set X=sum s_i x_i, P=sum x_i*x_i and Q=sum x_i x_i*. Then ||E(X*X)²||+||E(XX*)²||≤(||P||+||Q||)².

## Proof sketch

Expand the moments. Independence leaves exactly the two index pairings, subtracting their repeated diagonal: E(X*X)²=P²+sum_i x_i*Q x_i−sum_i(x_i*x_i)². Positivity bounds this by P²+||Q||P, hence its norm by||P||²+||P||||Q||. Apply the same calculation to x_i* and add. Only finite products of normalized circle measure are needed, and all integrands are continuous.

## Depends on

- [C*-algebra, not necessarily with an identity element](../../../../../operator-algebras/cstar-algebra-structure/cstar-foundations/cstar-algebra.md)

## Sources

- Uffe Haagerup, The Grothendieck inequality for bilinear forms on C*-algebras, Advances in Mathematics 56 (1985), 93–116, DOI 10.1016/0001-8708(85)90026-X; scan of the published original — [source edition](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1985_The_Grothendieck_inequality_for_bilinear_forms_on_C-star_algebras.pdf), Lemma4.1 and full finite moment calculation, printed p.111.
