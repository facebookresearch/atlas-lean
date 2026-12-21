# Lifting an element to the cycles object

Let $C$ be a concrete abelian category with an additive forgetful functor $U$ to abelian groups that preserves homology. For a complex $K$ of shape $c$ in $C$, fix a degree $i$. Write $Z_iK$ for its cycles object and $d_{ij}:K_i\to K_j$ for its differential. Take $x\in U(K_i)$ and $j=c.\mathrm{next}(i)$, the next degree (or $i$ if there is no outgoing edge). If $U(d_{ij})(x)=0$, the cycle constructor gives an element of $U(Z_i K)$ representing $x$.

Source: Mathlib, [`HomologicalComplex.cyclesMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ConcreteCategory.lean#L38 "HomologicalComplex.cyclesMk").
