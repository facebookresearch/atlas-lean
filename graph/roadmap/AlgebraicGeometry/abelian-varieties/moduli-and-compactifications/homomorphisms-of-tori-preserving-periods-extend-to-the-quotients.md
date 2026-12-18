# Homomorphisms of tori preserving the periods extend to the quotients

For $i = 1, 2$ let $\tilde G_i$ be a split torus over $S$ with a [set of periods](periods-and-polarizations-of-a-split-torus.md) $Y_i$, a [polarization](periods-and-polarizations-of-a-split-torus.md) $\phi_i$ and a [relatively complete model](relatively-complete-model-of-a-split-torus.md) $\tilde P_i$, where $A$, $I$ and $S$ are as in the definition of a relatively complete model, and let $G_i = P_i \setminus B_i$, where $P_i$ is a scheme proper over $A$ with $P_i \times_A A/I^n \cong (\tilde P_i \times_A A/I^n)/Y_i$ compatibly in $n \ge 1$ and $B_i \subset P_i$ is the reduced closed subscheme with $B_i \times_A A/I^n = (\tilde B_i \times_A A/I^n)/Y_i$ for all $n$, with $\tilde B_i = \tilde P_i \setminus \bigcup_{y \in Y_i} S_y(\tilde G_i)$ reduced; the $I$-adic completion of $G_i$ is canonically that of $\tilde G_i$. Then for every homomorphism of $S$-[group schemes](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md) $\tilde\alpha \colon \tilde G_1 \to \tilde G_2$ with $\tilde\alpha(Y_1) \subset Y_2$ there is a unique $S$-morphism $\alpha \colon G_1 \to G_2$ whose $I$-adic completion agrees with that of $\tilde\alpha$ under these isomorphisms.

## Depends on

- [Relatively complete model of a split torus](relatively-complete-model-of-a-split-torus.md)
- [Group schemes over a base](../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Periods and polarizations of a split torus](periods-and-polarizations-of-a-split-torus.md)

## Proof depends on

- [Algebraization of the quotient of a relatively complete model](algebraization-of-the-quotient-of-a-relatively-complete-model.md)

## Expansion

- Prove that the closed fibre $\tilde P \times_A A/I$ of a relatively complete model is connected (Mumford, 1972, Theorem 3.8).
- Prove that the algebraized quotient $P$ of a relatively complete model is irreducible (Mumford, 1972, Proposition 4.3).
- Prove that for a subtorus $\tilde H \subset \tilde G$ such that $Y^* = Y \cap \tilde H(K)$ has rank equal to the dimension of $\tilde H$ and closure $W_1$ of $\tilde H$ in a relatively complete model $\tilde P$, there is a finite subset $F \subset Y$ with $W_1 \cap S_y(U_0) = \emptyset$ for $y \notin F + Y^*$, where $U_0 = U \times_A A/I$ (Mumford, 1972, Definition 4.4 and Proposition 4.5).
- Prove that $\tilde P_1 \times_S \tilde P_2$ is a relatively complete model of $\tilde G_1 \times_S \tilde G_2$ with respect to $Y_1 \times Y_2$ and $\phi_1 \times \phi_2$ (stated without proof in Mumford, 1972, proof of Theorem 4.6).
- Prove that the projection $W_3 \to P_1$ is smooth of relative dimension $0$ outside $B_1$, where $W_3 \subset P_1 \times_S P_2$ is the reduced closed subscheme whose $I$-adic completion is the quotient by $Y_1 \times Y_2$ of the union of the translates of the $I$-adic completion of the closure of the graph of $\tilde\alpha$ in $\tilde P_1 \times_S \tilde P_2$ (stated without proof in Mumford, 1972, proof of Theorem 4.6, p. 258).
- Prove that $W_3 \cap (P_1 \times_S B_2) \subseteq B_1 \times_S B_2$ (Mumford, 1972, proof of Theorem 4.6, p. 258).
- Prove that $H = W_3 \cap (G_1 \times_S G_2)$ is the graph of a morphism $G_1 \to G_2$ whose $I$-adic completion is the formal morphism defined by $\tilde\alpha$, and that such a morphism is unique (Mumford, 1972, proof of Theorem 4.6, p. 258).

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: Theorem 3.8, Proposition 4.3, Definition 4.4, Proposition 4.5 and Theorem 4.6.
