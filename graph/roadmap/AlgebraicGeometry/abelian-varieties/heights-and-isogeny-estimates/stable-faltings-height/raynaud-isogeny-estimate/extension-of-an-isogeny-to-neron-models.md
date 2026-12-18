# Extension of an isogeny to Néron models

Let $K$ be either a number field (the global case) or the fraction field of a complete discrete
valuation ring of mixed characteristic whose residue field $k$ is perfect of characteristic $p > 0$
(the local case), and let $\mathcal{O}$ be its ring of integers. Let $u_K \colon A \to B$ be an
[isogeny](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$
over $K$, with kernel $M_K$ and degree $d = \# M_K(\bar K)$, for an algebraic closure $\bar K$ of
$K$. Let $\mathcal{A}$ and $\mathcal{B}$ be the [Néron models](../../../neron-model.md) of $A$ and $B$
over $\mathcal{O}$ (smooth separated group schemes of finite type over $\mathcal{O}$ with generic
fibres $A$ and $B$), and $\mathcal{A}^0$, $\mathcal{B}^0$ their open subgroup schemes with connected
fibres.

1. $u_K$ extends uniquely to a homomorphism $u \colon \mathcal{A} \to \mathcal{B}$ of group schemes
   over $\mathcal{O}$ (the morphism given by the Néron mapping property, as in [the extension of a
   morphism to Néron models](../../../../not-yet-classified/neron-models/map.md)), which restricts to $u^0 \colon \mathcal{A}^0 \to \mathcal{B}^0$; let
   $\mathcal{M} = \operatorname{Ker} u^0$, a group scheme over $\mathcal{O}$. In the global case, for
   a finite place $v$ of $K$ with completion $K_v$ and ring of integers $\mathcal{O}_v$,
   $\mathcal{A} \otimes_{\mathcal{O}} \mathcal{O}_v$ is the Néron model of $A_{K_v}$ over
   $\mathcal{O}_v$, and $u \otimes_{\mathcal{O}} \mathcal{O}_v$ extends $u_{K_v}$.
2. In the local case the following are equivalent: (i) $u$ is flat; (ii) $\mathcal{M}$ is flat over
   $\mathcal{O}$; (iii) $\mathcal{M}$ is quasi-finite over $\mathcal{O}$; (iv) $u^0 \otimes_{\mathcal{O}} k$
   is surjective. When they hold, the sequence of group schemes

    $$0 \to \mathcal{M} \to \mathcal{A}^0 \xrightarrow{u^0} \mathcal{B}^0 \to 0$$

    is exact for the fppf topology.
3. In the local case: if $A$ has good reduction, $u$ and $\mathcal{M}$ are finite and flat; if $A$
   has semistable reduction, $u$ and $\mathcal{M}$ are quasi-finite and flat; if $d$ is prime to $p$,
   $u$ and $\mathcal{M}$ are étale. If $A$ does not have semistable reduction, multiplication by $p$
   on $\mathcal{A}$, the extension of multiplication by $p$ on $A$, is not flat.
4. In the local case, every quasi-finite separated $\mathcal{O}$-scheme $X$ decomposes canonically as
   $X = \widehat{X} \sqcup X_2$, where $\widehat{X}$, the **finite part** of $X$, is finite over
   $\mathcal{O}$ (it is the completion of $X$ along its special fibre) and $X_2$ lies over
   $\operatorname{Spec} K$. If $X$ is a group scheme, $\widehat{X}$ is an open and closed subgroup
   scheme of $X$; if moreover $X$ is flat over $\mathcal{O}$ and commutative, the fppf quotient
   $X / \widehat{X}$ is an étale group scheme over $\mathcal{O}$, the extension by zero to
   $\operatorname{Spec} \mathcal{O}$ of its generic fibre.

Raynaud states 2 as immediate, referring to SGA 7 I, 2.2.1. In the semistable case of 3, $u$ factors
through multiplication by $d$ on $\mathcal{A}$, which has a quasi-finite kernel. Item 4 uses only
that $\mathcal{O}$ is henselian. Raynaud calls $\mathcal{A}^0$ the connected Néron model of $A$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that the extension $u$ of $u_K$ given by the Néron mapping property is a homomorphism of group
  schemes (item 1), and the compatibility of Néron models with the base change $\mathcal{O} \to
  \mathcal{O}_v$ to a completion;
- the flatness criteria of item 2 (*Hauteurs et isogénies*, Proposition 1.1.1, which cites SGA 7 I,
  2.2.1), with the fibrewise criterion of flatness for homomorphisms of group schemes;
- the decomposition of a quasi-finite separated scheme over a henselian local ring into its finite
  part and the rest (item 4, §1.2), and the étaleness of $X / \widehat{X}$.

## Depends on

- [Néron model of an abelian variety](../../../neron-model.md)
- [Extension of a morphism to Néron models](../../../../not-yet-classified/neron-models/map.md), for $u$
- [Isogenies of abelian schemes](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md), for isogenies and their
  degree
- [Abelian scheme](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties
- [Semistable reduction theorem for abelian varieties](../../../semistable-reduction-theorem.md), for
  semistable reduction in item 3

## Proof depends on

- [Flatness and étaleness criteria for homomorphisms of group
  schemes](../../../isogenies-and-quotients/flatness-and-etaleness-criteria-steps/flatness-and-etaleness-criteria-for-group-schemes.md), for item 2

## Sources

- M. Raynaud, *Hauteurs et isogénies*, in *Séminaire sur les pinceaux arithmétiques : la conjecture
  de Mordell*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: §1.0, p. 200 (the global and local cases);
  §1.1, p. 201 (the extension $u$, $u^0$ and $\mathcal{M}$, Proposition 1.1.1, Exemples 1.1.2 a)–c))
  and p. 202 (Exemple 1.1.2 d)); §1.2, p. 202 (quasi-finite group schemes and their finite part);
  bibliography, p. 233 (reference [5], SGA 7 I).
