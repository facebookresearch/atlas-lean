# Compact corners and homotopy of the Cuntz difference

Let $A$ and $B$ be separable complex C*-algebras and put $J=\mathcal K\otimes_{\min} B$, where $\mathcal K=\mathcal K(\ell^2(\mathbb N))$. Fix a rank-one projection $e\in\mathcal K$ and the corner $i_B(b)=e\otimes b$. Let $F$ be a split-exact covariant functor to abelian groups on separable complex C*-algebras, invariant under $*$-homomorphism homotopy, and assume each such rank-one corner induces an isomorphism under $F$.

If two $*$-homomorphisms $\Phi_+,\Phi_-:A\to M(\mathcal K\otimes_{\min} C([0,1],B))$ have differences in $\mathcal K\otimes_{\min} C([0,1],B)$, write $(\varphi_+^t,\varphi_-^t)$ for their endpoint pairs, obtained by multiplier extensions of coefficient evaluation. Then the two maps $F(A)\to F(B)$ at $t=0,1$ given by

$$
F(i_B)^{-1}\Delta_{F,J}(\varphi_+^t,\varphi_-^t)
$$

are equal. The ideal before applying the inverse corner is $J$, not the multiplier algebra. This is homotopy through one pair over the cylinder, not a claim about pointwise norm continuity of a path in the multiplier algebra.

## Proof sketch

Put $B_I=C([0,1],B)$, $J_I=\mathcal K\otimes_{\min}B_I$, and $r_t=\operatorname{id}_{\mathcal K}\otimes\operatorname{ev}_t:J_I\to J$. Evaluation has a constant-path section, so $r_t$ is surjective and nondegenerate; hence it extends to a $*$-homomorphism of multipliers. This map takes the differences into $J$. Naturality of the split-exact factorization gives

$$
\Delta_{F,J}(\varphi_+^t,\varphi_-^t)=F(r_t)\Delta_{F,J_I}(\Phi_+,\Phi_-).
$$

The corners commute with evaluation: $r_t i_{B_I}=i_B\operatorname{ev}_t$. Thus after applying the inverse of $F(i_B)$ the displayed map is $F(\operatorname{ev}_t)F(i_{B_I})^{-1}\Delta_{F,J_I}(\Phi_+,\Phi_-)$. The two evaluations are homotopic, so they induce the same map under $F$. The corner isomorphism is used only to remove the compact factor, not to define the split-exact difference.

## Depends on

- [The split-exact difference of a Cuntz pair](cuntz-quasihomomorphism-difference.md)
- [Spatial C*-tensor products](cstar-tensor-products.md)

## Expansion

Construct the extension of the surjective compact-coefficient evaluation to the multiplier algebra, identify its restriction to the specified ideal with $r_t$, and prove the rank-one corner square with this evaluation. Use these maps in the naturality square for the split-exact difference.

## Sources

- Nigel Higson, [*A characterization of KK-theory*](https://msp.org/pjm/1987/126-2/pjm-v126-n2-p04-s.pdf), *Pacific Journal of Mathematics* 126 (1987), 253–276, §1.3, p. 258, on nondegenerate multiplier extension and homotopy; §3, pp. 264–265, on the functor hypotheses; Definition 3.4, p. 266, on the inverse compact corner; and the endpoint-evaluation step in the proof of Theorem 3.7, p. 268.
