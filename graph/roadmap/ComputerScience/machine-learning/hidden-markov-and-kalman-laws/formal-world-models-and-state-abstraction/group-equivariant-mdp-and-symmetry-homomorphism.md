# Group-equivariant Markov decision processes

A group-equivariant MDP carries compatible actions of a symmetry group $G$ on its state and action spaces that leave rewards invariant and commute with transition probabilities.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite discounted MDP, and let $G$ be a finite group acting on $S$ via $(g, s) \mapsto L_g(s)$ and on $A$ via $(g, s, a) \mapsto K_g^s(a)$ (with each $L_g : S \to S$ and $K_g^s : A \to A$ bijective, $L_{gh} = L_g \circ L_h$, and $K_{gh}^s = K_g^{L_h(s)} \circ K_h^s$).

The pair $(\mathcal{M}, G)$ is a **$G$-equivariant MDP** (or an MDP with symmetry group $G$) if for every $g \in G$, $s, s' \in S$, and $a \in A$:

1. **Reward invariance.** $r(L_g(s), K_g^s(a)) = r(s, a)$.
2. **Transition equivariance.** $P(L_g(s') \mid L_g(s), K_g^s(a)) = P(s' \mid s, a)$.

A stationary stochastic policy $\pi$ on $\mathcal{M}$ is **$G$-equivariant** if $\pi(K_g^s(a) \mid L_g(s)) = \pi(a \mid s)$ for all $g \in G$, $s \in S$, and $a \in A$.

## Depends on

- [MDP homomorphisms and policy lifting](mdp-homomorphism-and-action-lifting.md)
- [A convolution layer is shift-equivariant](../../neural-networks/circular-convolution-equivariance/conv-layer-shift.md)

## Proof depends on

- [MDP homomorphisms and policy lifting](mdp-homomorphism-and-action-lifting.md)
- [A convolution layer is shift-equivariant](../../neural-networks/circular-convolution-equivariance/conv-layer-shift.md)

## Sources

- E. van der Pol, D. E. Worrall, H. van Hoof, F. A. Oliehoek, and M. Welling, *MDP homomorphic networks: group symmetries in reinforcement learning*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), 4199–4210, Section 2.2 ("MDP with Symmetries", equations (4)-(5)) and Section 3.1 (equation (10)). <https://proceedings.neurips.cc/paper_files/paper/2020/hash/2be5f9c2e3620eb73c2972d7552b6cb5-Abstract.html>
- B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*, SARA 2002, LNCS 2371, 196–211, Section 4 (symmetries and MDP homomorphisms). <https://doi.org/10.1007/3-540-45622-8_15>
