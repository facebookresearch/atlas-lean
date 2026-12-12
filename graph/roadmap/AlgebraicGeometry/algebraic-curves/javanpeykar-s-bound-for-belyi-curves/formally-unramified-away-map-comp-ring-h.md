# A polynomial map is unramified away from its critical values

Let `k` be an
algebraically closed field and `p ∈ k[X]` a polynomial whose derivative `p'` is nonzero. Let
`S = {p(r) : r ∈ k, p'(r) = 0}` and `s = ∏_{c ∈ S} (X - c)`. Then the ring map
`k[X]_s → k[X]_{s ∘ p}` induced by `q ↦ q ∘ p` (`Localization.awayMap (compRingHom p) s`),
the morphism `z ↦ p(z)` of the affine line restricted over `𝔸¹ ∖ S`, is formally
unramified.

B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265, proof
of Lemma 3.5, pp. 262–263 ("S₁ ∪ {∞} is the set of critical values of p₁"), in the direction
that `p` is unramified over the complement. Köck assumes characteristic zero and `p`
nonconstant; this statement needs only `p' ≠ 0`
(`formallyUnramified_awayMap_compRingHom_of_natDegree_pos` has Köck's hypotheses). The
point `∞` of `ℙ¹` and its fibre `p⁻¹(∞) = {∞}` are not formalized here.
