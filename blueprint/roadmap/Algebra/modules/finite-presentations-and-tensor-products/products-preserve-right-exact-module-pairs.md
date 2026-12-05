# Products preserve right-exact module pairs

Let \(R\) be a ring, not necessarily commutative, and \(I\) any index set. For each \(i\in I\), let \(A_i\xrightarrow{f_i}B_i\xrightarrow{g_i}C_i\) be maps of left \(R\)-modules with \(\operatorname{im}f_i=\ker g_i\) and \(g_i\) surjective. Then the coordinatewise pair \(\prod_i A_i\xrightarrow{\prod_i f_i}\prod_i B_i\xrightarrow{\prod_i g_i}\prod_i C_i\) is exact at \(\prod_i B_i\), and \(\prod_i g_i\) is surjective. The index set may be empty.

## Proof sketch

For \(c=(c_i)\), choose a preimage of every \(c_i\) under \(g_i\) and assemble them into a preimage of \(c\). If \(b=(b_i)\) is in the kernel of \(\prod_i g_i\), each \(b_i\) lies in \(\operatorname{im}f_i\); again choose coordinatewise preimages. The reverse inclusion follows from \(g_i f_i=0\) at each coordinate. These selections use the axiom of choice, without restricting the index set.

## Depends on

- [Module over a semiring](../module.md)

## Sources

- G. C. Modoi, [*The dual of Brown representability for some derived categories*](https://doi.org/10.1007/s11512-016-0239-1), Ark. Mat. 54 (2016), 485–498, Remark 1.3, p. 489: products of right modules over any ring are exact. Apply this to \(R^{\mathrm{op}}\) for left modules, and to the short exact sequences with middle terms \(A_i\) and \(B_i\) obtained by factoring \(f_i\) onto \(\ker g_i\).
- The Stacks Project, [Proposition 10.89.3, Tag 059K](https://stacks.math.columbia.edu/tag/059K), proof of (1) implies (2); [fixed source edition](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21206).
