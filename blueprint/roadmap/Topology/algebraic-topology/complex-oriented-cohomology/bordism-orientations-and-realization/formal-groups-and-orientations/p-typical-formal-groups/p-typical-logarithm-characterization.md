# The torsion-free logarithm criterion for p-typicality

Fix a prime $p$ and a torsion-free commutative $\mathbb Z_{(p)}$-algebra
$R$. A one-dimensional commutative formal group law $F/R$ is $p$-typical
if and only if

$$
\log_F(x)=\sum_{r\geq0}\ell_r x^{p^r},\qquad\ell_0=1,
$$

with $\ell_r\in R\otimes_{\mathbb Z}\mathbb Q$.

## Proof sketch

For each prime $q\ne p$, the root-average logarithm keeps exactly the
terms whose exponent is divisible by $q$. Vanishing of every such average
therefore kills exactly the exponents which are not powers of $p$.
Conversely, a logarithm with only $p$-power exponents makes all these
averages zero after rationalization. The logarithm has a compositional
inverse there, and $R\hookrightarrow R\otimes\mathbb Q$ is injective,
so those averages are already zero over $R$.

## Depends on

- [p-typical formal group laws](../../../p-typical-formal-groups.md)
- [Formal groups over Q-algebras have a unique logarithm](../formal-group-logarithm-rational.md)

## Proof depends on

- [Logarithm of a root average](formal-group-root-average-logarithm.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Definition A2.1.17 and the equivalence following Definition A2.1.22, pp. 347–348.
