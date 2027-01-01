# The determinant line in the key formula under descent

Let $g,d \ge 1$ be integers and $(S,f \colon A \to S,L)$ a
[datum of type $(g,d)$](extension-of-the-rank-one-key-formula.md), with abelian locus $U$.
Write $\mathcal G(L)$ for the theta group, the central extension

$$
1 \longrightarrow \mathbb G_{m,S} \longrightarrow \mathcal G(L)
\longrightarrow K(L) \longrightarrow 0
$$

on the torsor of frames of $L|_{K(L)}$ extending the theta group over $U$. For a $U$-scheme
$T$, a $T$-point is a pair $(x,\alpha)$ with $x \in K(L)(T)$ and $\alpha$ a
$\mathbb G_m$-equivariant automorphism of the frame torsor of $L_T$ over translation by $x$.
A **Lagrangian level subgroup** is a finite locally free subgroup scheme
$H \subseteq \mathcal G(L)$ of rank $d$ over $S$ with $H\cap \mathbb G_{m,S}=\{1\}$ as group
schemes.

Let $H$ be such a subgroup, $H_1$ its image in $K(L)$, $\lambda \colon A \to B=A/H_1$ the quotient
and $q \colon B \to S$ the structure map. Let $M_1$ be the line bundle on $B$ obtained by descending
$L$ with the action of $H$, so that $\lambda^*M_1 \cong L$. Take a section $a \in A(S)$ for which
the following cubist line bundle is symmetric, where $t_{\lambda(a)}$ is translation on $B$:

$$
M=t_{\lambda(a)}^*M_1 \otimes q^*((a^*L)^{-1}).
$$

For this descent system $(H,a)$, there is an isomorphism of line bundles on $S$

$$
\delta(B,M)^{\otimes 2d^2} \cong \delta(A,L)^{\otimes 2d},
\qquad \delta(B,M)=(q_*M)^{\otimes 2}\otimes\omega_{B/S},
$$

where $(S,q \colon B \to S,M)$ has type $(g,1)$. The isomorphism is compatible with admissible
base changes and changes of model. A base change $S' \to S$ is admissible if the inverse image
of $U$ is schematically dense in $S'$. A change of model includes $A$ as an open subgroup of a
semistable group scheme over $S$ agreeing with $A$ over $U$, with a cubist extension of $L$.

## Depends on

- [Extension of the rank-one key formula to semistable models](extension-of-the-rank-one-key-formula.md), for type $(g,d)$, $K(L)$, $\omega$ and $\delta$
- [Finite locally free group schemes and Cartier duality](../../deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md), for finite locally free subgroups and their ranks

## Proof depends on

- [Finite locally free group schemes and Cartier duality](../../deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md), for $K(L)/H_1$ and the algebra of functions of the Cartier dual of $H_1$
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for the class of $t_a^*L\otimes L^{-1}$ on the abelian fibres and the action of inversion on $\operatorname{Pic}^0$

## Expansion

State and link the extension of the theta group and descent of cubist bundles (IV, Theorem 2.4;
VI, Proposition 1.2), the determinant and differential comparisons for the quotient (VI,
Corollary 1.4.8; VIII, §1.1.3), and the torsion trivialization for the factor $a^*L$ introduced
by translation (I, Proposition 5.7; VIII, §1.5.2; Appendix 1, proof of Lemma 1.3).

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: Appendix 1, §1.2 and Lemma 1.3 with its
  proof, pp. 247–248, and §1.5, p. 249; VIII, §§1.0–1.2, pp. 187–190, and §§1.5.1–1.5.2,
  pp. 192–193. For the theta group, descent and torsion: I, §§4.2–4.4, p. 26, and Proposition
  5.7, p. 31; IV, Theorem 2.4 (i)–(iii), pp. 88–89; V, Definition 2.5.1, p. 114; VI,
  Proposition 1.2, p. 127, Corollary 1.4.8, p. 132, and §3.0, pp. 140–141.
