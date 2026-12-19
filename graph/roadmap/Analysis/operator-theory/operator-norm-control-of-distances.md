# Distance bound for a continuous semilinear map

Let $K,L$ be nontrivially normed fields and $\sigma:K\to L$ an isometric ring homomorphism. Let $E$ over $K$ and $F$ over $L$ be seminormed vector spaces. For a continuous $\sigma$-semilinear map $R:E\to F$ and any $x,y\in E$,

$$
d_F(Rx,Ry)\le\|R\|\,d_E(x,y).
$$

Here $R$ is additive with $R(cx)=\sigma(c)R(x)$ for $c\in K$, $\|R\|$ is the operator norm, and the distances are the pseudometrics induced by the seminorms.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`ContinuousLinearMap.dist_le_opNorm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Basic.lean#L227-L236).
