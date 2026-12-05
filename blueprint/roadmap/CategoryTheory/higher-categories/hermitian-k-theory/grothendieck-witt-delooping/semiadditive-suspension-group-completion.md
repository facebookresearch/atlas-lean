# Group completion from semiadditive suspension

Let $\mathcal E$ be a semiadditive $\infty$-category admitting suspensions and loops. Its group-like objects are closed under limits and colimits that exist in $\mathcal E$, and include all suspensions and loops. If $\Sigma$ is fully faithful on the group-like objects, then $\Omega\Sigma$ is left adjoint to their inclusion, and suspension of the unit $\mathrm{id}\to\Omega\Sigma$ is an equivalence.

## Proof sketch

For the assumed existing suspension $0\sqcup_x0$ and loop $0\times_y0$ diagrams, their mapping universal properties identify Map(Σx, y) with Map(x, Ωy) and give the adjunction without requiring all finite pushouts or pullbacks in E. Group-likeness is tested on represented and corepresented monoids, so the subgroup is closed under existing limits and colimits. Both loop and suspension objects are group-like. The monad ΩΣ has invertible unit on its image because Σ is fully faithful on the group-like objects, hence it is their reflection. Mapping Σ of the unit into an arbitrary object and using the adjunction proves that Σ of the unit is an equivalence.

## Depends on

- [A semiadditive infinity-category](../../semiadditivity/semiadditive-infinity-category.md)

## Expansion

1. Use the vanishing of reduced comparison maps in the suspension square to obtain the group-like loop value. Compare suspension of the unit with the counit on the fully faithful suspension subcategory and deduce the adjunction.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 3.3.5 with proof, p. 80.
