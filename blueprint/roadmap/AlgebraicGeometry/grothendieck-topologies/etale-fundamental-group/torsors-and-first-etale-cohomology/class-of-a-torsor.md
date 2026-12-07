# The class of a torsor

Let $(\mathcal{C}, J)$ be a site and $R$ a ring as in
[The extension attached to a torsor](extension-attached-to-a-torsor.md), such that sheafification
of presheaves of $R$-modules exists and commutes with the forgetful functor to sets, and such that
the category of sheaves of $R$-modules has Ext groups. For a sheaf $M$ of $R$-modules and an
$M$-torsor $P$, the *class* of $P$ is the extension class

$$[P] \in \operatorname{Ext}^1(R, M)$$

of the short exact sequence $0 \to M \to E_P \to R \to 0$ attached to $P$, with $R$ the constant
sheaf, in Mathlib's convention for the class of a short exact sequence
(`CategoryTheory.ShortComplex.ShortExact.extClass`). Then:

1. if there is a morphism of $M$-torsors $P \to P'$, then $[P] = [P']$;
2. for an automorphism $s$ of $M$, the twist $P^s$ has class $[P^s] = [P] \circ s^{-1}$, the image
   of $[P]$ under the map $\operatorname{Ext}^1(R, M) \to \operatorname{Ext}^1(R, M)$ induced by
   $s^{-1}$;
3. for a morphism $\alpha \colon M \to M'$ of sheaves of $R$-modules, an $M$-torsor $P$, an
   $M'$-torsor $P'$ and a morphism of sheaves of sets $\varphi \colon P \to P'$ with
   $\varphi(p \cdot m) = \varphi(p) \cdot \alpha(m)$, the image of $[P]$ under the map
   $\operatorname{Ext}^1(R, M) \to \operatorname{Ext}^1(R, M')$ induced by $\alpha$ is $[P']$.

Item 3 contains item 1 ($\alpha$ the identity) and item 2 ($\alpha = s^{-1}$ and $\varphi$ the
identity of $P$, from $P$ to $P^s$). Each follows from the naturality of extension classes, for the
morphism of short exact sequences $E_P \to E_{P'}$ induced by $\varphi$.

## Depends on

- [The extension attached to a torsor](extension-attached-to-a-torsor.md), for the extension $E_P$
- [Torsors under a sheaf of modules](torsors-under-a-sheaf-of-modules.md), for morphisms of
  torsors and the twist

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 21.4.3 (Tag 03AJ), the first paragraph of its proof (the element $\xi_{\mathcal{F}}$ of
  $H^1(\mathcal{C}, \mathcal{H})$ obtained from the pushout extension). Section 21.4 treats
  abelian sheaves, the case $R = \mathbb{Z}$; for sheaves of modules over a sheaf of rings
  $\mathcal{O}$, Lemma 21.5.1 (Tag 03F1) identifies
  $\operatorname{Ext}^1(\mathcal{O}, \mathcal{F})$ with $H^1(\mathcal{C}, \mathcal{F})$.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `CategoryTheory.ShortComplex.ShortExact.extClass` and
  `CategoryTheory.ShortComplex.ShortExact.extClass_naturality`, in
  `Mathlib/Algebra/Homology/DerivedCategory/Ext/ExtClass.lean`.
