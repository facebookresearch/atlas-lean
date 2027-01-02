# The scheme theoretic closure of finitely many rational points

Let `K` be a number field
with ring of integers `𝓞 K`, and `p : 𝒳 ⟶ Spec 𝓞 K` a separated morphism locally of finite
type. Write `𝒳_K = 𝒳 ×_{Spec 𝓞 K} Spec K` for the generic fibre and `j = pullback.fst : 𝒳_K ⟶ 𝒳`
for its projection. Let `P i : Spec K ⟶ 𝒳_K`, for `i` in a finite index type `ι`, be points of the
generic fibre that extend to morphisms `ε i : Spec 𝓞 K ⟶ 𝒳` (`P i ≫ j = Spec K ⟶ Spec 𝓞 K ⟶ 𝒳`).
Neither quasi-compactness of `p` nor `ε i ≫ p = 𝟙` is assumed: `ε i ≫ p` restricts on `Spec K` to
`P i ≫ pullback.snd`, the spectrum of a field endomorphism of `K`, hence of an automorphism, so
`ε i ≫ p` is an automorphism of `Spec 𝓞 K`. When the `ε i` are sections of `p`, `ε i ≫ p = 𝟙`,
each `P i` is a `K`-point, `P i ≫ pullback.snd = 𝟙`, as `Spec K ⟶ Spec 𝓞 K` is a monomorphism;
the case with `p` of finite type and the `ε i` sections of `p` is a special case. Let `F`
be the reduced closed subscheme of `𝒳_K` with points the `P i`: an ideal sheaf on `𝒳_K` whose
closed subscheme is reduced with underlying set the union of the images of the `P i`. These two
conditions pin `F` down, as a reduced closed subscheme is determined by its underlying set. Let `𝒦`
be the scheme theoretic closure of `F` in `𝒳`, the scheme theoretic image of `F ⟶ 𝒳_K ⟶ 𝒳`, with
closed immersion `(F.subschemeι ≫ j).imageι : 𝒦 ⟶ 𝒳`. Then:

* `𝒦` is finite over `𝓞 K`;
* `𝒦` is flat over `𝓞 K`;
* the generic fibre of `𝒦` is `F`: the preimage `j⁻¹ 𝒦`, the closed subscheme of `𝒳_K` cut out by
  the ideal sheaf `(F.subschemeι ≫ j).ker.comap j`, is `F`;
* as a set, `𝒦` is the union of the images of the `ε i`.

F. Pazuki, *Theta height and Faltings height*, arXiv:0907.1458v2, Definition 3.1, p. 11, for the
subscheme `𝒦`, in the special case of sections `ε i` of a separated morphism `p` of finite type;
the steps follow The Stacks Project, Lemma 26.21.11 (Tag 01KT), Lemma 29.6.7
(Tag 056B), Lemmas 29.42.9 (Tag 03GN) and 30.21.1 (Tag 02OG), Lemma 15.22.11 (Tag 0AUW) and
Lemma 29.26.16 (Tag 081I).
