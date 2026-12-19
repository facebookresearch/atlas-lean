# Base change of the Néron identity component in semistable reduction

**Theorem (Conrad, Corollary 4.5).** Let $R \to R'$ be a local extension of discrete valuation rings inducing an extension $K \subseteq K'$ of their fraction fields. Let $A$ be an abelian variety over $K$ and set $A_{K'} = A \times_{\operatorname{Spec} K} \operatorname{Spec} K'$. Write $\mathcal{N}_R(A)$ and $\mathcal{N}_{R'}(A_{K'})$ for the respective Néron models, and use the superscript $0$ for the open relative identity component, which retains the whole generic fiber and only the identity component of the special fiber.

Assume $A$ has semistable reduction over $R$: the special-fiber identity component of $\mathcal{N}_R(A)$ is an extension of an abelian variety by a torus. The Néron mapping property extends the identity on $A_{K'}$ to the base-change map. On relative identity components this map is an isomorphism:

$$\mathcal{N}_R(A)^0 \times_{\operatorname{Spec} R} \operatorname{Spec} R' \xrightarrow{\sim} \mathcal{N}_{R'}(A_{K'})^0.$$

Indeed, semistable reduction makes $\mathcal{N}_R(A)^0$ a semi-abelian scheme. Its base change is a semi-abelian model of $A_{K'}$, so the comparison theorem over $R'$ identifies it with the relative identity component of the new Néron model.

## Depends on

- [Néron model of an abelian variety](../neron-model.md), for the Néron mapping property

## Proof depends on

- [A semi-abelian model gives the relative identity component of the Néron model](semi-abelian-model-and-neron-identity-component.md)

## Sources

- B. Conrad, *Semistable reduction for abelian varieties* (2011), <http://math.stanford.edu/~conrad/mordellsem/Notes/L13.pdf>: §4, Corollary 4.5 and its proof, and the preceding construction of the base-change morphism (p. 11).
