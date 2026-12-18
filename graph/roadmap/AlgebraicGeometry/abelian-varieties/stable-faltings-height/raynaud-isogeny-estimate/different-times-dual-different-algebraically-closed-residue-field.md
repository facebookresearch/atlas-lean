# Different of an isogeny and of its dual over an algebraically closed residue field

Let $K$, its residue field $k$ and its ring of integers $\mathcal{O}$ be as in [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md), in the local case, with $k$ algebraically closed, and let $v$ be the valuation of $K$ with $v(\pi) = 1$ for a uniformizer $\pi$. Let $u_K \colon A \to B$ be an isogeny of abelian varieties over $K$ of degree $d$, $u'_K \colon B^\vee \to A^\vee$ the dual isogeny between the [dual abelian varieties](../../dual-abelian-variety.md), and $u$ and $u'$ their extensions to the [Néron models](../../neron-model.md). Then

$$v(\mathcal{D}_u) + v(\mathcal{D}_{u'}) = v(d) ,$$

where $\mathcal{D}_u$ and $\mathcal{D}_{u'}$ are the [differents](different-of-an-isogeny.md) of $u$ and $u'$.

## Depends on

- [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md)
- [Dual abelian variety](../../dual-abelian-variety.md)
- [Different of an isogeny](different-of-an-isogeny.md)
- [Néron model of an abelian variety](../../neron-model.md)
- [Cohomological dimension of a profinite group](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/cohomological-dimension.md)

## Proof depends on

- [Dimension of the cokernel of an isogeny on Greenberg realizations](cokernel-of-an-isogeny-on-greenberg-realizations.md)

## Expansion

- Define the absolute Galois group of $K$ (used without definition in Raynaud, *Hauteurs et isogénies*, §2.3, p. 209).
- Define the Galois cohomology groups $H^i(K, -)$ of a commutative group scheme over $K$ (used without definition in Raynaud, *Hauteurs et isogénies*, §2.3, p. 209).
- Define finite group schemes over $K$ and their order (used without definition in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210).
- Define the groups $\operatorname{Ext}^1(-, \mathbb{Q}/\mathbb{Z})$ in the category of commutative pro-algebraic $k$-groups (used without definition in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210, citing L. Bégueri, *Dualité sur un corps local à corps résiduel algébriquement clos*).
- Prove that the absolute Galois group of $K$ has [cohomological dimension](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/cohomological-dimension.md) $1$ when the residue field of $K$ is algebraically closed (used without proof in Raynaud, *Hauteurs et isogénies*, §2.3, p. 209, citing J.-P. Serre, *Corps locaux à corps résiduel algébriquement clos*, II 3.3).
- Prove that for a finite group scheme $M_K$ of order $d$ over $K$, the group $H^1(K, M_K)$ is the group of $k$-points of a quasi-algebraic $k$-group of dimension $v(d)$ (used without proof in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210, citing L. Bégueri, *Dualité sur un corps local à corps résiduel algébriquement clos*, Mém. Soc. Math. France 4 (1980), Théorème 4.3.3).
- Prove that for an abelian variety $A$ over $K$ and every integer $m$, the subgroup of $H^1(K, A)$ killed by $m$ is the group of rational points of a quasi-algebraic $k$-group (used without proof in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210, citing Bégueri, 8.1.1).
- Prove that for an abelian variety $A$ over $K$ with dual $A^\vee$ and Néron model $\mathcal{A}'$ of $A^\vee$, there is a canonical isomorphism $H^1(K, A) \cong \operatorname{Ext}^1(\underline{\mathcal{A}'}, \mathbb{Q}/\mathbb{Z})$, functorial in $A$, where $\underline{\mathcal{A}'}$ is the pro-algebraic $k$-group attached to $\mathcal{A}'$ by Greenberg's functor (used without proof in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210, citing Bégueri, 8.3.6).
- Prove that the neutral component of the cokernel $\underline{S}'$ of the morphism $\underline{u'} \colon \underline{\mathcal{B}'} \to \underline{\mathcal{A}'}$ obtained from $u'$ by Greenberg's functor is unipotent (stated without proof in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210).
- Prove that for a commutative quasi-algebraic $k$-group $S'$ whose neutral component is unipotent, the group $\operatorname{Ext}^1(S', \mathbb{Q}/\mathbb{Z})$ has the same dimension as $S'$ (stated without proof in Raynaud, *Hauteurs et isogénies*, §2.3, p. 210).

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234, <https://www.numdam.org/item/AST_1985__127__199_0/>: §2.3, pp. 209–210.
