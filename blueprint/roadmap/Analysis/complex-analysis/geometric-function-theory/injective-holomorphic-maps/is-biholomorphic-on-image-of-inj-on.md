# An injective holomorphic map is biholomorphic onto its image

Let `U ⊆ ℂ` be open and let
`f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`. Then `f` is a biholomorphic map
of `U` onto `f '' U` in the sense of `MetaMathlibExt.IsBiholomorphicOn`: `f '' U` is open, and some
inverse `g`, for example `invFunOn f U` (the witness used in the proof), is complex differentiable
on `f '' U`, maps `f '' U` bijectively onto `U` and inverts `f` on both sides. `U` need not be
connected.
