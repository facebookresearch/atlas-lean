# Value invariance and existence of equivariant optimal policies in symmetric MDPs

In a $G$-equivariant finite MDP, the optimal value function is $G$-invariant, the quotient onto $G$-orbits defines an MDP homomorphism, and there exists a $G$-equivariant optimal policy.

Let $(\mathcal{M}, G)$ be a finite discounted $G$-equivariant MDP with $\gamma \in [0, 1)$ and finite group $G$.

Then:

1. **Optimal value invariance.** For every $g \in G$, $s \in S$, and $a \in A$,

$$
Q^*(L_g(s), K_g^s(a)) = Q^*(s, a), \qquad V^*(L_g(s)) = V^*(s).
$$

2. **Orbit-quotient homomorphism.** Fixing one representative $s_0$ in each state orbit $[s] \in S/G$ and a group element $g_s \in G$ with $L_{g_s}(s) = s_0$, the orbit projection $f(s) = [s]$ together with action maps $g_s^A(a) = K_{g_s}^s(a)$ defines a surjective Ravindran–Barto MDP homomorphism onto the quotient MDP on $S / G$ with rewards $\bar{r}([s], a) = r(s_0, a)$ and transitions $\bar{P}([s'] \mid [s], a) = \sum_{s'' \in [s']} P(s'' \mid s_0, a)$.
3. **Existence of an equivariant optimal policy.** The uniform policy over optimal actions $\pi^*(a \mid s) = |A^*(s)|^{-1} \mathbf{1}_{a \in A^*(s)}$, where $A^*(s) = \arg\max_{a \in A} Q^*(s, a)$ is nonempty finite, is both optimal and $G$-equivariant.

**Proof outline.** For each $g \in G$, the transformed value $V_g(s) = V^*(L_g(s))$ satisfies the Bellman optimality equation by reward invariance, transition equivariance, and bijectivity of $K_g^s$, so uniqueness of the Bellman fixed point yields $V_g = V^*$ and hence $Q^*(L_g(s), K_g^s(a)) = Q^*(s, a)$. It follows that $K_g^s(A^*(s)) = A^*(L_g(s))$, making the uniform-over-maximizers policy $G$-equivariant.

## Depends on

- [Group-equivariant Markov decision processes](group-equivariant-mdp-and-symmetry-homomorphism.md)
- [Optimal value equivalence and policy lifting under MDP homomorphisms](mdp-homomorphism-optimal-value-equivalence.md)

## Proof depends on

- [Group-equivariant Markov decision processes](group-equivariant-mdp-and-symmetry-homomorphism.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Sources

- E. van der Pol, D. E. Worrall, H. van Hoof, F. A. Oliehoek, and M. Welling, *MDP homomorphic networks: group symmetries in reinforcement learning*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), 4199–4210, Theorem 1. <https://proceedings.neurips.cc/paper_files/paper/2020/hash/2be5f9c2e3620eb73c2972d7552b6cb5-Abstract.html>
- B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*, SARA 2002, LNCS 2371, 196–211, Theorem 3. <https://doi.org/10.1007/3-540-45622-8_15>
