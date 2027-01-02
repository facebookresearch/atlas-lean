# Tangent spaces of an abelian subvariety and of the quotient

Let $B$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-scheme.md) over $\mathbb{C}$, $C$ an abelian subvariety of $B$ with
inclusion $\iota \colon C \to B$, and $(A, \nu)$ a [quotient](../../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) of $B$ by $C$.
With $Y_C$, $Y_B$, $Y_A$ the tangent spaces at the origin and $d\iota$, $d\nu$ the differentials at the origin of
[holomorphic $1$-forms and tangent spaces](../forms-and-differentials-at-the-origin.md),
the sequence of complex vector spaces

$$0 \to Y_C \xrightarrow{\ d\iota\ } Y_B \xrightarrow{\ d\nu\ } Y_A$$

is exact. In particular $d\iota$ identifies $Y_C$ with the kernel of $d\nu$. The map $d\nu$ is also surjective.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $\mathbb{C}$
- [Quotient of an abelian variety by an abelian subvariety](../../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md), for abelian
  subvarieties and the quotient $(A, \nu)$
- [Holomorphic $1$-forms and tangent space of a complex abelian variety](../forms-and-differentials-at-the-origin.md),
  for the differentials at the origin

## Proof depends on

- [Quotient of an abelian variety by an abelian subvariety](../../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md), for
  $C = \mathrm{Ker}(\nu)$ with $\nu$ surjective, so that $\iota$ is the inclusion of the kernel of $\nu$
- [Differentials and pullbacks of surjective homomorphisms](../surjections-and-pullback.md), for the surjectivity of $d\nu$

## Expansion

This node is still to be broken down. A good expansion states and links:

- the exact sequence $0 \to \mathrm{Tgt}_e(N) \to \mathrm{Tgt}_e(G) \to \mathrm{Tgt}_e(H)$ of tangent spaces of a surjective
  homomorphism $G \to H$ of group varieties with kernel $N$, which comes from the dual numbers (Milne, *Algebraic
  Groups*, proof of Proposition 1.63), applied to $\nu$, whose kernel is $C$;
- the identification of the tangent spaces at the origin of the varieties $C$, $B$ and $A$ with the holomorphic tangent
  spaces of $C(\mathbb{C})$, $B(\mathbb{C})$ and $A(\mathbb{C})$, under which the maps of that sequence are $d\iota$ and $d\nu$.

## Sources

- Shimura (1973), as cited on the page on [weight-two cusp forms as holomorphic $1$-forms](../cusp-forms-as-one-forms-on-the-modular-jacobian.md):
  §1, p. 525 (not read; unverified), for the quotient $(A, \nu)$ with $C = \mathrm{Ker}(\nu)$, and for (1.2).
- J. S. Milne, *Algebraic Groups: The theory of group schemes of finite type over a field*, Cambridge Studies in
  Advanced Mathematics 170, Cambridge University Press, 2017; author's version
  <https://www.jmilne.org/math/Books/iAG2017.pdf>, page numbers of that version: proof of Proposition 1.63, p. 25 (for a
  surjective homomorphism $\varphi \colon G \to H$ of group varieties with kernel $N$, the exact rows
  $0 \to N(k[\varepsilon]) \to G(k[\varepsilon]) \to H(k[\varepsilon])$ and $0 \to N(k) \to G(k) \to H(k)$ give the exact
  sequence $0 \to \mathrm{Tgt}_e(N) \to \mathrm{Tgt}_e(G) \to \mathrm{Tgt}_e(H)$ of kernels).
