# The finite residue quotient is a self-dual Koszul module

Let R be a commutative ring spectrum and x1,...,x_r a finite list of degree-zero coefficients. Define K_s=⊗_R cofib(x_i^s:R→R), s≥1, and K=K_1. These are finite R-cell modules and D_R K_s≃Sigma^(-r)K_s. Consequently Hom_R(K,Y)≃Sigma^(-r)(K⊗_R Y), so the K-null objects are precisely the relative K-homology-acyclic objects. No equality of coefficient rings is used to identify these modules. Choose coherent representatives and power diagrams for each R-linear degree-zero endomorphism x_i. The actual tower map K_(s+1)→K_s is the finite tensor of the cofiber maps of the commuting arrow squares whose left vertical map is x_i, right vertical map is id_R, and horizontals are x_i^(s+1) and x_i^s. The coherent power diagrams fix their compositions and the compatible unit maps R→K_s.

## Proof sketch

Dualize the actual cofiber triangle R→R→R/x_i^s. Its dual is the fiber of the same degree-zero multiplication, namely Sigma^(-1)(R/x_i^s). Finite tensor duality multiplies these shifts, giving Sigma^(-r)K_s. Each quotient is finite cell, so dualizability gives the displayed internal mapping/tensor equivalence. This is the specified spectral Koszul object, not an ordinary quotient algebra substituted by coefficients. The direct Koszul fiber maps use the dual squares with left identity and right multiplication by x_i. Dualizing those actual squares gives exactly the stated inverse cofiber maps, rather than an inverse limit of unspecified isomorphic objects.

## Depends on

- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)

## Sources

- T.Barthel, D.Heard and G.Valenzuela, Local duality in algebra and topology, Advances in Mathematics335(2018)563–663, DOI10.1016/j.aim.2018.07.017; checked authorv3 of31July2018. — [checked author edition](https://arxiv.org/pdf/1511.03526v3), Definition3.2/Lemma3.3 pp.18–19; Proposition3.5 p.19, exact dual cofiber proof. The author Kos_s is Sigma^(-r)K_s for degree-zero generators.
