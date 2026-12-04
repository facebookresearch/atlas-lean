# Pullback of étale cohomology along a morphism of schemes

Let $g \colon Y \to X$ be a morphism of schemes and $R$ a ring. The inverse image functor
$g^{-1}$ from sheaves of $R$-modules on the small étale site $X_{\mathrm{et}}$ to sheaves of
$R$-modules on $Y_{\mathrm{et}}$, the sheafification of the left Kan extension along
$U \mapsto U \times_X Y$, is exact and left adjoint to the direct image $g_*$, and it takes the
constant sheaf with value an $R$-module $A$ on $X_{\mathrm{et}}$ to the constant sheaf with value
$A$ on $Y_{\mathrm{et}}$. Hence for a sheaf $F$ of $R$-modules on $X_{\mathrm{et}}$, a sheaf $G$ on
$Y_{\mathrm{et}}$ and a morphism $c \colon g^{-1} F \to G$ there are maps

$$g^* \colon \operatorname{Ext}^n(R, F) \longrightarrow \operatorname{Ext}^n(R, G), \qquad n \ge 0,$$

with $R$ the constant sheaves, applying $g^{-1}$, identifying $g^{-1} R$ with $R$ and composing
with $c$. They are compatible with composition: precomposing $c$ with $g^{-1}(f)$ for a morphism
$f \colon F' \to F$ corresponds to composing with $f$ before $g^*$, and composing $c$ with a morphism
$G \to G'$ corresponds to composing with it after $g^*$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the inverse image functor $g^{-1}$, left adjoint to $g_*$, as the sheaf associated to the colimit
  presheaf of Stacks' Section 59.36, and its exactness (Definition 59.36.1, Tag 03Q0, and Lemma
  59.36.2, Tag 03Q1, item 1);
- the identification of $g^{-1}$ of a constant sheaf with the constant sheaf, from
  $g^{-1} h_V = h_{Y \times_X V}$ for $V$ étale over $X$ (Lemma 59.36.2, item 4) applied to the
  constant scheme, and its version for sheaves of $R$-modules;
- the induced maps on $\operatorname{Ext}^n$ from an exact functor, and their compatibility with
  composition on either side.

## Depends on

- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md), for
  constant sheaves on small étale sites

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Section 59.36 (Tag 03PZ), inverse image, with Definition 59.36.1 (Tag 03Q0) and Lemma 59.36.2
  (Tag 03Q1).
