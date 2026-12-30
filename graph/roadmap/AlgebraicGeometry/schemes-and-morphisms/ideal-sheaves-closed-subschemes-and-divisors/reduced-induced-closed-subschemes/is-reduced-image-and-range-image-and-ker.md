# The scheme theoretic image of a reduced scheme

Let `f : X ⟶ Y` be a morphism of schemes
with `X` reduced, and let `f.image` be its scheme theoretic image, the closed subscheme of `Y` cut
out by the kernel ideal sheaf `f.ker`. Then `f.image` is reduced, its underlying set (the range of
the closed immersion `f.imageι`) is the closure of the image of `f`, and `f.ker` is the ideal sheaf
of functions vanishing on that closure: `f.image` is the reduced induced closed subscheme on the
closure of the image of `f`. No quasi-compactness is assumed: the underlying set follows from the
description of `f.ker`.

The Stacks Project, Lemma 29.6.7 (Tag 056B), with Lemma 29.6.1 (Tag 01R6) for the scheme theoretic
image. The case of a quasi-compact `f`, where `f.ker` is the kernel of `𝒪_Y → f_* 𝒪_X` and
Lemma 29.6.3 (Tag 01R8), (1), (2) and (4), also describes its ideal sheaf and underlying set, is a
special case.
