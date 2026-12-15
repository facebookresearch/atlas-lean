# Dimension of the cokernel of an isogeny on Greenberg realizations

Let $K$, its residue field $k$, its ring of integers $\mathcal{O}$, the isogeny $u_K \colon A \to B$ and its extension $u \colon \mathcal{A} \to \mathcal{B}$ to the [Néron models](../../neron-model.md) be as in [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md), in the local case, and let $v$ be the valuation of $K$ with $v(\pi) = 1$ for a uniformizer $\pi$ of $\mathcal{O}$. Let $\underline{u} \colon \underline{\mathcal{A}} \to \underline{\mathcal{B}}$ be the morphism of pro-algebraic $k$-groups obtained from $u$ by Greenberg's functor, and $\underline{S}$ its cokernel. Then $\underline{S}$ is a quasi-algebraic $k$-group of dimension $v(\mathcal{D}_u)$, where $\mathcal{D}_u$ is the [different](different-of-an-isogeny.md) of $u$.

## Depends on

- [Extension of an isogeny to Néron models](extension-of-an-isogeny-to-neron-models.md)
- [Néron model of an abelian variety](../../neron-model.md)
- [Different of an isogeny](different-of-an-isogeny.md)

## Proof depends on

None.

## Expansion

- Define Greenberg's functor on $\mathcal{O}_n$-schemes and the functor $X \mapsto \underline{X} = \varprojlim_n \operatorname{Gr}(X \otimes_{\mathcal{O}} \mathcal{O}_n)$ on $\mathcal{O}$-schemes (used without definition in Raynaud, *Hauteurs et isogénies*, §2.2, pp. 208–209, citing M. Greenberg, *Schemata over local rings*, Ann. of Math. 73 (1961), and J.-P. Serre, *Corps locaux à corps résiduel algébriquement clos*).
- Define pro-algebraic $k$-groups (used without definition in Raynaud, *Hauteurs et isogénies*, §2.2, p. 208).
- Define quasi-algebraic $k$-groups and their dimension (used without definition in Raynaud, *Hauteurs et isogénies*, §2.2, p. 208).
- Define the Lie algebra $\operatorname{Lie}(G)$ of a group scheme $G$ over $\operatorname{Spec} \mathcal{O}$ (used without definition in Raynaud, *Hauteurs et isogénies*, §2.2, p. 209).
- Prove that for a smooth $\mathcal{O}$-scheme $X$ of pure relative dimension $e$, the $k$-scheme $\operatorname{Gr}(X \otimes_{\mathcal{O}} \mathcal{O}_n)$ is smooth of pure dimension $ne$ (stated without proof in Raynaud, *Hauteurs et isogénies*, §2.2, pp. 208–209, citing Greenberg).
- Prove that the functor $X \mapsto \underline{X}$ transforms group schemes over $\mathcal{O}$ into pro-algebraic $k$-groups (stated without proof in Raynaud, *Hauteurs et isogénies*, §2.2, p. 209).
- Prove that for the Néron model $\mathcal{N}$ of an abelian variety over $K$ and $n$ large enough, there is an isomorphism, the exponential, of $\pi^n \operatorname{Lie}(\mathcal{N})$ onto $\operatorname{Ker}(\mathcal{N}(\mathcal{O}) \to \mathcal{N}(\mathcal{O}_n))$, compatible with the pro-algebraic structures (stated without proof in Raynaud, *Hauteurs et isogénies*, §2.2, p. 209).

## Sources

- M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234, <https://www.numdam.org/item/AST_1985__127__199_0/>: §2.2, pp. 208–209, Lemme 2.2.1.
