# Schlichting’s symmetric Grothendieck–Witt spectrum

Let $k$ be a commutative ring with $1/2\in k$ and $\mathcal A$ a small pointed $k$-linear dg category with weak equivalences and duality. Write $C^{[j]}$ for the dg category of bounded complexes of finite free $k$-modules with duality shifted by $j$ (Schlichting, Definition 1.35). For a poset $P$, the dg extension category $P\mathcal B$ has finite-support families of objects of $\mathcal B$ with a strictly triangular degree-one matrix $q$ satisfying $dq+q^2=0$. Use the product poset $\mathbb Z^n$ with coordinatewise negation as duality, with duality on extensions as in §1.15. Set $\mathcal A^{(n)}=\mathbb Z^n((C^{[1]})^{\otimes n}\otimes\mathcal A)$, with $\mathcal A^{(0)}=\mathcal A$.

Write $R_i^{(n)}$ for the $n$-fold iteration, in the diagonal simplicial degree $i$, of the edgewise Waldhausen construction: the one-direction stage is the full diagram category on arrows in $[i]^{\mathrm{op}}\star[i]$ whose diagonal entries are zero and whose triples give admissible short exact sequences. The exact-diagram condition uses dg-exact triples, i.e. those exact in the degree-zero cycles of the pretriangulated hull. Impose the diagram conditions separately in each of the $n$ directions, then take the diagonal; the dg weak-equivalence structure is the saturation of the diagram pair with acyclic diagrams as its acyclic subcategory (Schlichting §4.6). Write $(-)^h$ for Schlichting's category of symmetric forms, taking weak equivalences as its form-preserving arrows. The $n$th $\Sigma_n$-space is
$$GW(\mathcal A)_n=\big|i\longmapsto(wR_i^{(n)}\mathcal A^{(n)})^h\big|.$$
The permutations act on the $n$ construction directions and the shifted tensor factors.

For the comparison in §5.2, put $\mathcal A^{(0,n)}=\mathbb Z^{n+1}(C^{[0]}\otimes(C^{[1]})^{\otimes n}\otimes\mathcal A)$. Let $K(\mathcal A)_{n+1}=|wS_\bullet^{(n+1)}\mathcal A^{(0,n)}|$, let $\widetilde K(\mathcal A)_{n+1}=|(wR_\bullet^{(n+1)}\operatorname{Fun}([1],\mathcal A^{(0,n)}))^h|$ (arrow reversal duality), and let $GW(\mathcal A)^w_{n+1}=|(wR_\bullet^{(n+1)}(\mathcal A^{(n+1)})^w)^h|$ (the acyclic dg subcategory). Then
$$\widetilde{GW}(\mathcal A)_n=GW(\mathcal A)^w_{n+1}\times^h_{GW(\mathcal A)_{n+1}}\widetilde K(\mathcal A)_{n+1}\times^h_{K(\mathcal A)_{n+1}}*,$$
with the acyclic inclusion, cone functor and edgewise forgetful map of (5.3)–(5.6). Fix a pointed map $\epsilon\colon S^1\to GW(k)_1$ whose adjoint lifts the multiplication form $\langle1\rangle\colon S^0\to GW(k)_0$ along $GW(k)_0\to\widetilde{GW}(k)_0\xleftarrow{\sim}\Omega GW(k)_1$, as in (5.7).

The $\Sigma_n\times\Sigma_m$-equivariant bonding maps are
$$(S^1)^{\wedge n}\wedge GW(\mathcal A)_m\xrightarrow{\epsilon^{\wedge n}\wedge 1}GW(k)_1^{\wedge n}\wedge GW(\mathcal A)_m\xrightarrow{\cup}GW(\mathcal A)_{n+m}.$$
The cup product of §5.1 makes $GW(k)$ a commutative symmetric ring spectrum and $GW(\mathcal A)$ a module spectrum over it.

## Construction

The monoidal functors (5.2) on dg categories, extension categories and arrow diagrams restrict to the iterated exact-diagram subcategories. Their monoidal maps induce the cup products on realizations and their permutation, associativity and unit coherences. Proposition 5.3 identifies (5.6) as an equivalence at degree zero, producing the lift in (5.7).

## Depends on

- [Exact and DG categories with weak duality](exact-and-dg-duality-with-weak-equivalences.md)
- [Pointed prespectra and their spectrification](../grothendieck-witt-delooping/pointed-prespectrum-data.md)

## Expansion

1. Give the pointwise exact iterated arrow diagrams their extension-category duality. Use the cone and restriction maps of (5.3) for the homotopy pullback defining the unit lift, and compute the symmetry and associativity of the cup powers in (5.8).

## Sources

- Schlichting, Hermitian K-theory, derived equivalences and Karoubi's fundamental theorem, Journal of Pure and Applied Algebra 221 (2017), 1729–1844, DOI 10.1016/j.jpaa.2016.12.026 — [publication](https://doi.org/10.1016/j.jpaa.2016.12.026). Checked edition: Author version arXiv:1209.0848v3, 7 September 2016. Numbered locators and printed pages refer to that checked edition. §§1.5, 1.12, 1.15, 4.1–4.2; equations (5.1)–(5.6), Proposition 5.3, Definition 5.4 and equations (5.7)–(5.8), pp. 49–53.
