# The source-law criterion for a p-typical coordinate change

Fix a prime $p$ and a commutative $\mathbb Z_{(p)}$-algebra $R$. Let $F/R$
be $p$-typical and let $f:F\to G$ be an isomorphism of one-dimensional
commutative formal group laws. Then $G$ is $p$-typical if and only if

$$f^{-1}(x)=\mathop{\sum}_{i\geq0}{}^F t_ix^{p^i}$$

for coefficients $t_i\in R$ with $t_0$ a unit. The isomorphism is strict
exactly when $t_0=1$. This expansion depends on the source law $F$.

## Proof sketch

Expand $f^{-1}(x)=\sum_{m\geq1}^F c_mx^m$ uniquely. For a prime $q\ne p$,
let $h_q$ be the root average for $G$. The homomorphism identity for
$f^{-1}$ gives

$$f^{-1}(h_q(x))=[1/q]_F\left(\sum_{j=1}^q{}^F f^{-1}(\zeta_q^jx)\right).$$

If $q\nmid m$, the scalars $\zeta_q^{jm}$ run through all $q$th roots,
so that summand is the zero root average of $F$ applied to $c_mx^m$.
If $q\mid m$, all those scalars are one and the inverse $q$-series
leaves $c_mx^m$. Thus

$$f^{-1}(h_q(x))=\mathop{\sum}_{m\geq1}{}^F c_{qm}x^{qm}.$$

The root-average descent theorem places both sides over $R$. The map
$R\to R[\zeta_q]$ is injective: the integral cyclotomic ring has a
free basis containing $1$, and this split inclusion remains split after
base change to $R$. Uniqueness of $F$-sum coordinates therefore says this
vanishes precisely when all $c_{qm}$ vanish in $R$. Requiring this for every prime $q\ne p$ leaves exactly
the indices $p^i$. The linear coefficient of $f^{-1}$ is a unit, and is
one precisely when $f$ is strict. This proof uses the integral vanishing
definition, so it also applies to coefficient rings with $p$-torsion.

## Depends on

- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/commutative-formal-group-law.md)
- [p-typical formal group laws](../../../p-typical-formal-groups.md)
- [Isomorphism of formal group laws](../../../../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-iso.md)
- [Strict isomorphisms of formal group laws](../../../formal-group-isomorphisms.md)

## Proof depends on

- [The formal-group sum coordinates of an invertible series](formal-group-adic-sum-expansion.md)
- [The root-of-unity average of a formal group](../p-typical-formal-groups/formal-group-root-of-unity-average.md)
- [Integral descent and order of a root average](../p-typical-formal-groups/formal-group-root-average-descent.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Lemma A2.1.26 and its full if-and-only-if proof, pp. 349–350; the q-average calculation uses qth roots.
