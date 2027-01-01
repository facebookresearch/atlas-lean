# Range selmer To Sha

Let `W` be an elliptic curve over a perfect field `K`, let `f` be a family of field extensions
of `K` and let `m` be a natural number. Then the range of the map `W.selmerToSha f m` from the
`m`-Selmer group to the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevich f W.galoisPoints 1` is the `m`-torsion subgroup
`AddSubgroup.torsionBy _ m` of the Tate-Shafarevich group. The usual statement, for `m ≠ 0`, is
the special case; for `m = 0` both sides are the whole Tate-Shafarevich group.
