# Low-mutation sampling formulas for finite-alleles models

Under Kingman's coalescent with a general $K$-allele recurrent mutation model, no closed-form sampling formula is known beyond parent-independent mutation. Expanding the sampling probability in the mutation rate $\theta$ gives a leading coefficient, to which only the most parsimonious genealogies contribute, that does have closed forms when few distinct alleles are observed.

- [Leading-order sampling probability for two observed alleles](leading-order-sampling-probability-for-two-observed-alleles.md)
- [Leading-order sampling probability for three observed alleles under reversible mutation](leading-order-sampling-probability-for-three-observed-alleles-under-reversible-mutation.md)

## Remarks

Bhaskar, Kamm and Song derive the formulas on the pages above as follows (arXiv version, Sections 2 and 4), writing $\mathcal O$ for the set of observed alleles, $O = |\mathcal O|$, $\tilde q(\mathbf n)$ for the coefficient of $\theta^{O-1}$ in the sampling probability and $\Lambda(\mathbf n)$ as on those pages. Unwinding the sampling recursion, each mutation contributes a factor $\theta$, so only genealogies with exactly $O-1$ mutations contribute at order $\theta^{O-1}$, one mutation creating each non-ancestral observed type. The proof builds an urn process related to the coalescent: the leading coefficient decomposes as a sum over mutation trees on $\mathcal O$ of a $\mathbf P$-dependent product times a purely combinatorial probability, and a martingale property of the urn gives that probability. Writing $\tilde q = \Lambda(\mathbf n)\,\tilde r(\mathbf n)$ yields a recursion for $\tilde r$ that is solved combinatorially for $O \le 4$.

## Sources

- Anand Bhaskar, John A. Kamm, Yun S. Song, "Approximate sampling formulae for general finite-alleles models of mutation", *Advances in Applied Probability* 44 (2012), 408–428, <https://doi.org/10.1239/aap/1339878718>; preprint arXiv:1109.2386, <https://doi.org/10.48550/arXiv.1109.2386>. Numbering of the arXiv version: Section 2 (model, recursion, expansion, $\Lambda$), Section 3 (closed forms for $O = 2, 3, 4$ and the reversible $O = 3$ corollary), Section 4 (urn construction and recursion for $\tilde r$).
