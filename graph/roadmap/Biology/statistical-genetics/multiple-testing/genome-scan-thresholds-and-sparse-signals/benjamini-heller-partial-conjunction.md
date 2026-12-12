# Partial conjunction tests for replicability

The partial conjunction null that fewer than $u$ of $n$ studies have an effect is tested validly by combining the $n-u+1$ largest p-values, and applying BH to these p-values controls the FDR of replicability claims.

Let feature $i$ have p-values $p_{i1},\dots,p_{in}$ from $n$ studies, independent across studies, with order statistics $p_{i(1)}\le\dots\le p_{i(n)}$, and let $H^{u/n}_i$ state that at most $u-1$ of the $n$ studies have nonzero effect, $1\le u\le n$.

**Theorem (Benjamini and Heller, 2008).** Under the hypotheses above the Bonferroni and Simes partial conjunction p-values

$$
p_i^{u/n,\mathrm{B}}=\min\bigl\{1,(n-u+1)\,p_{i(u)}\bigr\},\qquad p_i^{u/n,\mathrm{S}}=\min_{u\le j\le n}\Bigl\{\frac{n-u+1}{j-u+1}\,p_{i(j)}\Bigr\}\wedge1,
$$

are valid for $H^{u/n}_i$ (Bonferroni under arbitrary dependence across studies, Simes under independence across studies). Under independence across studies the Fisher partial conjunction p-value $\Pr\bigl(\chi^2_{2(n-u+1)}\ge-2\sum_{j=u}^{n}\log p_{i(j)}\bigr)$ is also valid, with value $0$ if some $p_{i(j)}=0$. If the partial conjunction p-values are independent across features, the BH procedure applied to them controls the FDR of partial conjunction rejections.

## Depends on

None.

## Proof depends on

- [Conjunction test for shared genetic association](../../association-tests/bayesian-rare-variant-detection/rare-variant-admixture-family-and-liability-tests/conjunction-test-for-shared-genetic-association.md)
- [Benjamini–Hochberg FDR control](../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/integral-false-discovery-proportion-bh-r.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Partial conjunction hypotheses.
2. Valid combining functions on the largest p-values.
3. Screening with BH across features.

## Sources

- [Y. Benjamini and R. Heller, *Screening for partial conjunction hypotheses*, Biometrics 64 (2008), 1215-1222](https://doi.org/10.1111/j.1541-0420.2007.00984.x)
