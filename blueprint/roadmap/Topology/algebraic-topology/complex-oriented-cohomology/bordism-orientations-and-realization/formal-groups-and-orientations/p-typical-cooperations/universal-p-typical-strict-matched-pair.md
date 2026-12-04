# The universal strict matched-pair coefficient ring

Fix a prime $p$, let $V$ be the universal $p$-typical coefficient ring,
and set $A=VT=V[t_1,t_2,\ldots]$ with $|t_i|=2(p^i-1)$. Put $t_0=1$.
The ring $A$ represents strict matched pairs: for every commutative
$\mathbb Z_{(p)}$-algebra $R$, coefficient specialization gives a natural
bijection between ring homomorphisms $A\to R$ and strict matched pairs
over $R$.

The universal pair $(F_L,f,F_R)$ is constructed by taking the universal
law along the coefficient inclusion $\eta_L:V\to A$ and defining

$$g(x)=\sum_{i\geq0}^{F_L}t_ix^{p^i},\qquad f=g^{-1},\qquad
F_R(X,Y)=f\bigl(F_L(g(X),g(Y))\bigr).$$

The target law is classified by a ring map $\eta_R:V\to A$. Both maps
are integral maps of graded rings.

## Proof sketch

The series $g$ has linear coefficient one, so coefficient recursion
constructs its compositional inverse over $A$. Transport of $F_L$
along $f$ defines $F_R$, and the source-law coordinate criterion makes
it $p$-typical. Its classifying map $\eta_R$ exists by the universal
property of $V$.

For a matched pair over $R$, the universal source-law property first
specifies $V\to R$. The coordinate criterion and uniqueness of its
$F$-sum expansion specify exactly one sequence $(t_i)_{i\geq1}$ in $R$.
The polynomial-ring coefficient map then gives exactly one $A\to R$.
Conversely that coefficient map specializes the displayed universal
pair. These constructions are inverse and commute with specialization.
Every formula preserves the displayed homological degrees.

## Depends on

- [The split p-typical Lazard coefficient map](../p-typical-formal-groups/p-typical-lazard-retract.md)
- [A strict matched pair of p-typical formal groups](p-typical-strict-matched-pair.md)

## Proof depends on

- [The formal-group sum coordinates of an invertible series](formal-group-adic-sum-expansion.md)
- [The source-law criterion for a p-typical coordinate change](p-typical-coordinate-characterization.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, The coefficient-ring argument following A2.1.26 and Theorem A2.1.27(a)–(c), pp. 350–351.
