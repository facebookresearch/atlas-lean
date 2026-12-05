# Abstract integral Weierstrass model

**Abstract integral Weierstrass model**, also called a **Weierstrass model** (B. Conrad,
*Minimal models for elliptic curves*, Definition 2.4, p. 2; the name, p. 6). Let `R` be a discrete
valuation ring with fraction field `K` and residue field `k`, and let `E` be an elliptic curve
over `K`, presented by a Weierstrass equation (see `WeierstrassCurve.PlanarWeierstrassModel` for
why this matches the source). An abstract integral Weierstrass model of `E` over `R` consists of

* a scheme `𝒲` with a proper flat morphism `f : 𝒲 ⟶ Spec R`;
* an isomorphism `i : 𝒲_K ≅ E` of `K`-schemes, where `𝒲_K` is the generic fibre, the pullback of
  `f` along `Spec K → Spec R`, and `E` is `E.ProjectiveScheme`;

such that

* `𝒲` is normal. Mathlib has no predicate for normal schemes; this is encoded as: every stalk of
  `𝒲` is an integrally closed domain (the definition of a normal scheme: every local ring is a
  normal domain);
* the special fibre `𝒲_k`, the pullback of `f` along `Spec k → Spec R`, is `1`-dimensional
  (`topologicalKrullDim` of its underlying space is `1`) and geometrically irreducible (Mathlib's
  `GeometricallyIrreducible` for the morphism `𝒲_k ⟶ Spec k`: its base change to every field is
  irreducible);
* `𝒲_k ⟶ Spec k` is smooth at the reduction `ε(k)` of `ε`, i.e. that point lies in Mathlib's
  `Scheme.Hom.smoothLocus` of `𝒲_k ⟶ Spec k` (the points where the stalk map is formally smooth;
  as `𝒲_k ⟶ Spec k` is locally of finite presentation, these are the points where it is smooth);

where `ε : Spec R ⟶ 𝒲` is a section of `f` whose generic fibre `Spec K ⟶ 𝒲_K` is carried by `i`
to the identity `E.zeroSection`, and `ε(k)` is the image of the point of `Spec k` under the
special fibre `Spec k ⟶ 𝒲_k` of `ε`.

Deviation: the source speaks of "the unique `ε ∈ 𝒲(R) = E(K)` extending the identity of `E`".
Here `ε` is a field (data) with the extension property. Its existence follows from properness
(valuative criterion) and its uniqueness from separatedness; neither is a field, and they are
not proved here. Since `ε` is unique, including it as data does not change the notion.
