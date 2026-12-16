# Schanuel’s comparison of two projective presentations

Let $M$ be a module over a commutative ring $R$ with identity. For $j=1,2$, suppose $0\to K_j\xrightarrow{i_j}P_j\xrightarrow{q_j}M\to0$ is short exact and $P_j$ is projective. There are $R$-linear isomorphisms $u:K_1\oplus P_2\to P_1\oplus K_2$ and $v:P_1\oplus P_2\to P_1\oplus P_2$ satisfying

$$
v\circ(i_1\oplus 1_{P_2})=(1_{P_1}\oplus i_2)\circ u,
\qquad (0,q_2)\circ v=(q_1,0).
$$

Here $(q_1,0)$ sends $(x,y)$ to $q_1(x)$ and $(0,q_2)$ sends it to $q_2(y)$. Thus the two enlarged presentations are isomorphic by a map inducing the identity on $M$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../module.md)
- [Linear map](../linear-map.md)
- [Exact pair of maps and exact sequences of groups](../exact-sequence-groups.md)
- [Projectivity via a section of the canonical free cover](projective-modules-and-the-canonical-free-cover.md)

## Proof depends on

- [Lifting a map from a projective semimodule through a surjection](projective-lifting.md)

## Expansion

- Define the direct sum $N_1\oplus N_2$ of two $R$-modules as the set of pairs $(n_1,n_2)$ with $n_j\in N_j$, with componentwise addition and scalar multiplication (Altman and Kleiman, 2013, (4.15), p. 21).
- Define, for $R$-linear maps $f_j:N_j\to N_j'$, the map $f_1\oplus f_2:N_1\oplus N_2\to N_1'\oplus N_2'$ by $(n_1,n_2)\mapsto(f_1(n_1),f_2(n_2))$ (used without definition in Altman and Kleiman, 2013, (5.25), p. 28).
- Prove that there is an $R$-linear map $\pi:P_2\to P_1$ with $q_2=q_1\circ\pi$ (Altman and Kleiman, 2013, (5.25), p. 28).
- Prove that $\theta(x,y)=(x+\pi(y),y)$ is an automorphism of $P_1\oplus P_2$ with inverse $(x,y)\mapsto(x-\pi(y),y)$ (Altman and Kleiman, 2013, (5.25), p. 29).
- Prove that $(q_1,0)\circ\theta=(q_1,q_2)$, where $(q_1,q_2)(x,y)=q_1(x)+q_2(y)$ (Altman and Kleiman, 2013, (5.25), p. 29).
- Prove that $\theta$ maps $\ker(q_1,q_2)$ isomorphically onto $\ker(q_1,0)=i_1(K_1)\oplus P_2$ (Altman and Kleiman, 2013, (5.25), p. 29).
- Prove that, with the roles of the two sequences exchanged, there is an automorphism $\theta'$ of $P_1\oplus P_2$ with $(0,q_2)\circ\theta'=(q_1,q_2)$ that maps $\ker(q_1,q_2)$ isomorphically onto $\ker(0,q_2)=P_1\oplus i_2(K_2)$ (Altman and Kleiman, 2013, (5.25), p. 29).

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Lemma (5.25), pp. 28–29, including the commutative diagram.
- The Stacks Project, [Commutative Algebra, Lemma 10.109.1 (Tag 00O3)](https://stacks.math.columbia.edu/tag/00O3), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the diagram of the two enlarged short exact sequences.
