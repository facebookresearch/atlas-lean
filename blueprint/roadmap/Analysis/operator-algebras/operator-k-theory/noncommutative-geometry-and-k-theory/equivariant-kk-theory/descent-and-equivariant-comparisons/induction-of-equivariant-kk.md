# Induction in equivariant KK

For closed H⊂G, induction gives KK^H(A,B)→KK^G(Ind_H^G A,Ind_H^G B), preserving products
and identity classes. A cycle operator induces by Ftilde(s)=∫_H (h·F) α(sh)dh for a
Bruhat function α.

## Proof sketch

The averaged field satisfies Ftilde(sh)=h^{-1}·Ftilde(s). Its global norm variation
under g is at most ||F|| sup_s∫_H|α(g^{-1}sh)−α(sh)|dh, which tends to zero by the
strengthened Bruhat choice. Compact cycle defects follow on properly supported fibre
integrals and vanish at infinity after multiplication by an induced coefficient. Product
and homotopy arguments then give induction. A pointwise unaveraged F is used only for
H-invariant F.

## Depends on

- [Equivariant KK groups](equivariant-kk-groups.md)
- [Induced equivariant Hilbert modules](induced-hilbert-module.md)
- [Bruhat functions for closed subgroups](bruhat-function.md)

## Proof depends on

- [Existence of Bruhat functions](bruhat-function-existence.md)
- [Naturality of equivariant products](../equivariant-cycles-and-products/equivariant-product-functoriality.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 20.5.4 and averaged operator formula, pp.209–210.
