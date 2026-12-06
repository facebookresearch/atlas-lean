# Wittstock extension into B(H)

Let $E$ be a closed operator subspace of a complex C*-algebra $A$, and let $u:E\to B(H)$
be completely bounded. There is a completely bounded extension $\widetilde u:A\to B(H)$
with $\|\widetilde u\|_{\mathrm{cb}}=\|u\|_{\mathrm{cb}}$. The codomain is the full
bounded-operator algebra; no assertion of extension into an arbitrary C*-subalgebra is
made.

## Proof sketch

Normalize a nonzero u to cb norm1. Its Paulsen corner map is UCP on the two-by-two
system in M2(A+). Arveson extends it to M2(A+) while fixing the scalar diagonal
projections. Their fixed-projection Stinespring identities make the extension preserve
the corners; the upper off-diagonal corner gives a completely contractive extension of
u. Rescale and restrict from the unitization to A. The zero map has the zero extension;
restriction gives the reverse norm inequality.

## Depends on

- [Closed operator subspaces](closed-operator-subspace.md)
- [Completely bounded linear maps](completely-bounded-map.md)
- [C*-algebra, not necessarily with an identity element](../../../../cstar-algebra-structure/cstar-foundations/cstar-algebra.md)

## Proof depends on

- [Complete contractivity and Paulsen-system positivity](paulsen-positivity-criterion.md)
- [Arveson extension theorem](../../operator-systems/representations-and-extensions/arveson-extension.md)
- [Stinespring dilation theorem](../../../../stinespring-dilation.md)
- [Coefficient inclusion into a unitization](../../../../operator-k-theory/unitization-coefficient-inclusion.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), Theorem 13.3 and its displayed compression formula.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.25, the completely bounded extension analogue.
