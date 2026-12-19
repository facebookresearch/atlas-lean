# Two-species endotactic permanence

**Theorem (Craciun, Nazarov and Pantea, §6.2, Theorem 6.4, p. 17).** Let $\mathcal R$ be the finite reaction set of a two-species endotactic network. Each reaction $P\to P'\in\mathcal R$ has source and target complexes $P,P'\in\mathbb Z_{\ge0}^2$. Endotacticity means that, for each nonzero direction $v\in\mathbb R^2$, among the reactions with $(P'-P)\cdot v\ne0$, every reaction whose source minimizes $P\cdot v$ has $(P'-P)\cdot v>0$. If there are no such reactions, the condition is vacuous for that direction.

For each reaction $P\to P'\in\mathcal R$, let $\kappa_{P\to P'}(t)$ be a piecewise differentiable rate on $t\ge0$, with all rates taking values in $(\eta,1/\eta)$ for some common $0<\eta<1$. For a concentration vector $c=(c_1,c_2)$ and a source complex $P=(p_1,p_2)$, write $c^P=c_1^{p_1}c_2^{p_2}$. The mass-action equation is

$$
\dot c(t)=\sum_{P\to P'\in\mathcal R}\kappa_{P\to P'}(t)c(t)^P(P'-P).
$$

Let $S=\operatorname{span}_{\mathbb R}\{P'-P:P\to P'\in\mathcal R\}$ be the stoichiometric subspace. For $c_0\in\mathbb R_{>0}^2$, the positive stoichiometric compatibility class through $c_0$ is $(c_0+S)\cap\mathbb R_{>0}^2$. Solutions from positive initial concentrations exist and stay positive for all $t\ge0$ (§6.1, proof of Theorem 6.2, p. 15). The system is permanent: each positive class has a compact subset in which every trajectory starting in that class eventually stays. The compact subset is chosen for the fixed system and class; the entry time may depend on the initial concentration.

The proof reuses the nested forward-invariant polygons from the planar persistence argument and shows eventual entry into a fixed polygon of the family (§6.2, proof of Theorem 6.4, p. 17).

## Depends on

- [Is Endotactic](../chemical-reaction-network-theory/persistence-of-mass-action-systems/strongly-endotactic-permanence/is-endotactic.md)
- [Permanent $\kappa$-variable mass-action system](../chemical-reaction-network-theory/persistence-of-mass-action-systems/permanent-kappa-variable-mass-action-system.md)

## Proof depends on

- [Directional dominance of a source monomial](directional-dominance-of-a-source-monomial.md)

## Sources

- Gheorghe Craciun, Fedor Nazarov and Casian Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, arXiv:1010.3050v2 (2011), Definition 2.6 and equation (2.1) (p. 4), Definitions 2.9–2.10 (p. 5), Definitions 4.2–4.3 (pp. 8–9), §6.1, Theorem 6.2 (p. 14) and equations (6.4)–(6.5) in its proof (p. 15), and §6.2, Theorem 6.4 (p. 17). <https://arxiv.org/abs/1010.3050v2>
