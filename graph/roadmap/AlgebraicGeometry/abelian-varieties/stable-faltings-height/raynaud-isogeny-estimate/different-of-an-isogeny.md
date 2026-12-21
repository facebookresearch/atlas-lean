# Different of an isogeny

Let $K$, $\mathcal{O}$ and an isogeny $u_K \colon A \to B$ of [abelian varieties](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of
dimension $g$ over $K$, with its extension $u \colon \mathcal{A} \to \mathcal{B}$ to the Néron models and $u^0 \colon
\mathcal{A}^0 \to \mathcal{B}^0$, be as in [Extension of an isogeny to Néron
models](extension-of-an-isogeny-to-neron-models.md). Let $\omega_{\mathcal{A}/\mathcal{O}}$ be the
invertible sheaf on $\mathcal{A}$ of relative differential forms of maximal degree $g$, and
$\omega_{\mathcal{A}} = \varepsilon^* \omega_{\mathcal{A}/\mathcal{O}}$ its pull-back by the unit
section $\varepsilon$, so that $\omega_{\mathcal{A}} = \det(\operatorname{Lie} \mathcal{A})^\vee$,
the $\mathcal{O}$-dual of the top exterior power of the Lie algebra; define $\omega_{\mathcal{B}}$
in the same way. Put $\omega_u = \omega_{\mathcal{A}} \otimes \omega_{\mathcal{B}}^{-1}$.

Since $u_K$ is étale, the map $\omega_{\mathcal{B}} \to \omega_{\mathcal{A}}$ induced by $u$ is
injective, and tensoring with $\omega_{\mathcal{B}}^{-1}$ gives a canonical injection $\mathcal{O}
\hookrightarrow \omega_u$. The **different** of $u$ is the nonzero ideal $\mathcal{D}_u$ of
$\mathcal{O}$ such that this injection identifies $\omega_u$ with $\mathcal{D}_u^{-1}$, that is,
$\omega_u = \mathcal{O}(\mathcal{D}_u^{-1})$. Equivalently, $\operatorname{Lie}(u) \colon
\operatorname{Lie} \mathcal{A} \to \operatorname{Lie} \mathcal{B}$ is injective and its
determinant, computed in local bases, generates $\mathcal{D}_u$.

1. $\mathcal{O} / \mathcal{D}_u$ is supported at the places $v$ of $K$ where $u_v$ is not étale; in
   the local case the length of the $\mathcal{O}$-module $\operatorname{Coker} \operatorname{Lie}(u)$
   is $v(\mathcal{D}_u)$.
2. If $u^0$ is surjective, so that $0 \to \mathcal{M} \to \mathcal{A}^0 \to \mathcal{B}^0 \to 0$ is
   exact for the fppf topology, then $\omega_u$ is the pull-back by the unit section of $\mathcal{M}$
   of the relative dualizing sheaf $\omega_{\mathcal{M}/\mathcal{O}}$.
3. In the local case, if $u$ is quasi-finite and $\widehat{\mathcal{M}}$ is the finite part of
   $\mathcal{M}$, then $u = v \circ \widehat{u}$ with $\widehat{u} \colon \mathcal{A}^0 \to
   \mathcal{A}^0 / \widehat{\mathcal{M}}$ finite and $v \colon \mathcal{A}^0 / \widehat{\mathcal{M}}
   \to \mathcal{B}^0$ étale; $\mathcal{D}_u = \mathcal{D}_{\widehat{u}}$, and $\mathcal{D}_u
   \mathcal{O}_{\widehat{\mathcal{M}}}$ is the different ideal of the finite $\mathcal{O}$-algebra
   $\mathcal{O}_{\widehat{\mathcal{M}}}$, which is generically étale.

Raynaud introduces the name with item 3: for a finite flat morphism $X \to Y$ of smooth $S$-schemes,
étale over a schematically dense open subscheme of $X$, the trace identifies the relative dualizing
sheaf with the inverse of an invertible ideal, the classical inverse different; for a homomorphism of
group schemes this ideal comes from an ideal of $\mathcal{O}_S$, which gives the classical different
of the kernel.

## Expansion

- Define the Lie algebra $\operatorname{Lie} G$ of a [group scheme](../../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md) $G$ over $\operatorname{Spec} \mathcal{O}$ (used without definition in Raynaud, *Hauteurs et isogénies*, §1.3, p. 202).
- Define the sheaf $\omega_{X/S}$ of relative differential forms of maximal degree of a [smooth](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) morphism $X \to S$ (used without definition in Raynaud, *Hauteurs et isogénies*, §1.3, p. 202).
- Define finite morphisms of schemes (used without definition in Raynaud, *Hauteurs et isogénies*, §1.3, p. 203).
- Define the different of a finite, generically étale $\mathcal{O}$-algebra, for $\mathcal{O}$ as in [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md) (used without definition in Raynaud, *Hauteurs et isogénies*, §1.3, p. 204).
- Prove that for $\mathcal{O}$ as in [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md) and a [smooth](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) [group scheme](../../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md) $G$ over $\operatorname{Spec} \mathcal{O}$ with unit section $\varepsilon$, $\varepsilon^* \omega_{G/\mathcal{O}} \cong \det(\operatorname{Lie} G)^\vee$ (stated without proof in Raynaud, *Hauteurs et isogénies*, §1.3, p. 202).
- Define the trace $\operatorname{Tr} \colon u_* \omega_{X/S} \to \omega_{Y/S}$ of a finite [flat](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md) morphism $u \colon X \to Y$ of [smooth](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) $S$-schemes of the same relative dimension $n$ (used without definition in Raynaud, *Hauteurs et isogénies*, §1.3, p. 203, citing B. Mazur and L. Roberts, *Local Euler characteristics*, Invent. Math. 9 (1970), appendix).
- Prove that for a finite [flat](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md) morphism $u \colon X \to Y$ of [smooth](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) $S$-schemes of the same relative dimension $n$, its trace satisfies $\operatorname{Tr}(f\, u^* \eta) = \operatorname{Tr}_{X/Y}(f)\, \eta$ for local sections $f$ of $\mathcal{O}_X$ and $\eta$ of $\omega_{Y/S}$, where $\operatorname{Tr}_{X/Y}$ is the [algebra trace](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md) of the finite locally free $\mathcal{O}_Y$-algebra $u_* \mathcal{O}_X$ (used without proof in Raynaud, *Hauteurs et isogénies*, §1.3, p. 203, citing B. Mazur and L. Roberts, *Local Euler characteristics*, Invent. Math. 9 (1970), appendix).
- Prove that for a finite [flat](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md) morphism $u \colon X \to Y$ of [smooth](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) $S$-schemes of the same relative dimension $n$, the map $u_* \omega_{X/S} \to \mathcal{H}om_{\mathcal{O}_Y}(u_* \mathcal{O}_X, \omega_{Y/S})$, $\omega \mapsto (f \mapsto \operatorname{Tr}(f \omega))$, is an isomorphism (used without proof in Raynaud, *Hauteurs et isogénies*, §1.3, p. 203, citing B. Mazur and L. Roberts, *Local Euler characteristics*, Invent. Math. 9 (1970), appendix).

## Depends on

- [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md), for $u$,
  $u^0$, $\mathcal{M}$ and the finite part $\widehat{\mathcal{M}}$
- [Néron model of an abelian variety](../../neron-model.md)
- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Group schemes over a base](../../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Trace of an element of a commutative algebra](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md)

## Proof depends on

None.

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: §1.3, pp. 202–204 ($\omega_{\mathcal{A}}$,
  $\omega_u$ and its interpretation through $\mathcal{M}$, p. 202; the different $\mathcal{D}_u$, its
  support and the trace, p. 203; the comparison with the classical different and item 3, p. 204);
  proof of Lemme 2.2.1, p. 209 (the length of $\operatorname{Coker} \operatorname{Lie}(u)$).
