# The finite dual-line Thom space is a projective space

For $n\ge0$, there is a based homeomorphism

$$
\operatorname{Th}(\lambda_n)\cong\mathbb{CP}^{n+1},
$$

with the right-hand basepoint the last-coordinate line. On the total line bundle, its restriction to the complement of this point sends $(L,\phi)$ to $[v,\phi(v)]$ for any nonzero $v\in L$. Scaling $v$ does not change the projective point, and this map is complex-linear in the fiber coordinate.

## Proof sketch

Atiyah Proposition4.3 identifies a projective complement with W⊗_C L*. Choose a one-dimensional complementary W, so the bundle is precisely the dual tautological line. Explicitly, [v,t] with v≠0 recovers L=Cv and the functional phi determined by phi(v)=t. In the chart v_i=1 these maps are mutual continuous inverses. The finite base is compact Hausdorff, so the Thom disk/sphere quotient is the one-point compactification of the total line. Compactifying the open complement adds its last point. The case n=0 gives the usual complex-oriented D^2/S^1 sphere.

## Depends on

- [dual line inverse character model](dual-line-inverse-character-model.md)
- [thom space](../thom-space.md)

## Sources

- M.F.Atiyah, Thom complexes, Proceedings of the London Mathematical Society(3)11(1961)291–310. — [checked source](https://doi.org/10.1112/plms/s3-11.1.291), Proposition4.3 p.304; §4 p.303 defines the bundle as dual L*. With P_k=CP^(k−1), take k=n+1 and one complementary dimension. §2 p.296 gives finite-base Thom/one-point-compactification comparison.
