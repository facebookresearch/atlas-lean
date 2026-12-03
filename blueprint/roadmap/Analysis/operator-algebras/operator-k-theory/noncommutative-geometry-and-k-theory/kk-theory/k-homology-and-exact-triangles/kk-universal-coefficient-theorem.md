# The non-equivariant UCT for bootstrap KK

Let A be a separable complex C*-algebra belonging to Boot and B a separable complex
C*-algebra. For i∈Z/2 there is a natural short exact sequence
$0→⊕_{r=0,1}Ext¹_Z(K_r(A),K_{r+i+1}(B))→KKᵢ(A,B)→⊕_{r=0,1}Hom_Z(K_r(A),K_{r+i}(B))→0$. It
splits as groups, generally without a natural splitting. The map to Hom is induced by
Kasparov product on K-theory.

## Proof sketch

Use Rosenberg–Schochet’s UCT as presented in Blackadar23.1.1, and transport along the
bootstrap KK presentation identified in Meyer–Nest6.2. Expand the source’s degree-zero
Hom map and degree-one Ext map into the displayed parity formula. Do not replace Boot by
all separable nuclear algebras.

## Depends on

- [The bootstrap subcategory of KK](bootstrap-kk-category.md)
- [Operator K0 as KK from the scalars](operator-k0-as-kk.md)
- [Operator K1 as odd KK from the scalars](operator-k1-as-kk.md)
- [The Kasparov product on groups](../kasparov-products/kasparov-product.md)

## Proof depends on

- [Semisplit extension triangles in KK](semisplit-extension-triangle.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, 2nd edition, Cambridge University Press, 1998 (MSRI Publications 5), author corrected copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 23.1.1, pp.233–234, including degree and splitting conventions.
- Ralf Meyer and Ryszard Nest, The Baum–Connes conjecture via localisation of categories, Topology 45 (2006), 209–259 — [checked edition](https://arxiv.org/abs/math/0312292), §6.2, paragraphs following Theorem 6.6, identifying the bootstrap category and UCT applicability.
