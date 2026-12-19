# The character of the good-choice comparison scalars

**Lemma (from Pazuki, §2.3.1, p. 8, equation (1) and the remarks that follow).** Let $A$ be an abelian variety over a field $K$ of characteristic zero, and let $L$ be a symmetric ample line bundle, rigidified at the origin, that defines a principal polarization on $A$. Let $r$ be a positive even integer and put $n=r^2$. Assume every point of $A$ killed by $n$ is rational over $K$, write $A_n(K)$ for the group of these points, and put $M=L^{\otimes n}$. For $x\in A_n(K)$, let $t_x$ be translation by $x$.

Let $(i_x)$ and $(i'_x)$ be two good choices of isomorphisms $t_x^*M\to M$, and write $i'_x=\lambda_x i_x$ for their pointwise comparison scalars $\lambda_x\in K^\times$. Then $x\mapsto\lambda_x^n$ is a group homomorphism from $A_n(K)$ to the multiplicative group $K^\times$.

**Proof.** For $x,y\in A_n(K)$, let $c_{x,y}$ and $c'_{x,y}$ be the factors in the two good-choice composition laws, so $i_x\circ t_x^*i_y=c_{x,y}i_{x+y}$ and $i'_x\circ t_x^*i'_y=c'_{x,y}i'_{x+y}$. These equalities use the canonical identification $t_{x+y}^*M\cong t_x^*t_y^*M$. Substituting $i'_z=\lambda_z i_z$ into the primed law, and using that pullback by $t_x$ fixes scalars in $K$, gives

$$
c'_{x,y}\lambda_{x+y}=c_{x,y}\lambda_x\lambda_y.
$$

Both composition factors have $n$-th power $1$. Taking $n$-th powers therefore gives $\lambda_{x+y}^n=\lambda_x^n\lambda_y^n$, as claimed.

## Depends on

- [Good choice of isomorphisms](good-choice-of-isomorphisms.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.1, pp. 7–8 for the setup, and p. 8, equation (1) and the subsequent remarks, for the composition factors and the pointwise scalar comparison.
