# A normal Noetherian local domain of dimension at least two has depth at least two

Let `A` be a Noetherian local domain that is integrally closed (`IsIntegrallyClosed A`) with
`2 ≤ ringKrullDim A`. Then `2 ≤ IsLocalRing.depth A`, where `A` is regarded as a module over
itself.

This is the depth part of the implication (1) ⇒ (2) of Stacks, Tag 031S (Lemma 10.157.4), whose
proof uses Lemma 10.119.2 there; the proof here is a direct one: for `0 ≠ x ∈ 𝔪`, the maximal
ideal is not associated to `A / x A` (otherwise `𝔪` is principal or `A` is not normal).
