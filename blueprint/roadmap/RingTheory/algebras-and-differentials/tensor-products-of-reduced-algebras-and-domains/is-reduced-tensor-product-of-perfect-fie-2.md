# Is Reduced tensor Product of perfect Field of is Reduced

Over a perfect field `k`, the tensor product `A ⊗[k] B` of two reduced `k`-algebras is
reduced.

This is the Stacks project, Algebra, Lemma 10.43.5 (Tag 034N): "Let `k` be a field. Let `S` be a
geometrically reduced `k`-algebra. Let `R` be any reduced `k`-algebra. Then `R ⊗_k S` is
reduced", for a perfect field, where every reduced algebra is geometrically reduced
(`Algebra.isReduced_tensorProduct_of_perfectField`); it gives Varieties, Lemma 33.6.7 (4)
(Tag 035Z) for affine schemes. The proof follows that of Lemma 10.43.5: reduce to `B` of
finite type, which embeds into a finite product of fields.
