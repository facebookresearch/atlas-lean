# A hypercomplete topos that is not Postnikov complete

Let G be the profinite product of countably many copies of Z/2 and let T be the site of
finite continuous G-sets. The hypercomplete infinity-topos Shv(T)^∧ is not Postnikov
complete. In the source example, the hypersheafification F of the presheaf product_{i≥1}
K(Z/2,i) has trivial π₀, while π₀(lim_n τ_≤n F) is nontrivial.

## Proof sketch

The zeroth homotopy sheaf of the limit is the sheaf associated to U ↦ product_i
H^i(U,Z/2). Pull back the powers of the degree-one generator along each factor of G;
their product determines a class not killed by any finite cover. Thus the canonical
tower of F fails to converge although the ambient topos is hypercomplete.

## Depends on

- [Sheafification on a small infinity-site](../presentations-and-descent/infinity-sheafification.md)
- [Hypercompletion of an infinity-topos](infinity-topos-hypercompletion.md)
- [Postnikov-complete infinity-topos](postnikov-complete-infinity-topos.md)
- [Postnikov towers and pretowers](postnikov-tower.md)

## Sources

- Shubhodip Mondal and Emanuel Reinecke, On Postnikov completeness for replete topoi, Homology, Homotopy and Applications 27(1) (2025), DOI 10.4310/HHA.2025.v27.n1.a 10 — [checked edition](https://arxiv.org/pdf/2210.14146v2), Example 3.17, including its cohomology-class argument.
