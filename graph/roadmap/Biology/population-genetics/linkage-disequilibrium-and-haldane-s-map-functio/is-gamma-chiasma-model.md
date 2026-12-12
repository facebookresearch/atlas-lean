# Is Gamma Chiasma Model

The **gamma renewal model of chiasma placement**, without obligate chiasma, with shape `v`, on a
bivalent whose genetic map is measured in Morgans from its left end `0`: the model of Wong, Wenger,
Hartl and Wirth (2018, Methods), who start the renewal process at a chiasma `10^5` base pairs before
the chromosome, with the process started instead in equilibrium.

* The shape is `v ≥ 1`.
* The chiasmata are the points of an equilibrium renewal process (Gallager 2011, §4.8.3): the
  distance `T 0` from the left end to the first chiasma has the equilibrium residual law of the
  gamma law of shape `v` and scale `1 / (2 v)`, of density `P(d > x) / E d` on `[0, ∞)` for `d`
  of that gamma law; the distances `T (n + 1)` between successive chiasmata have that gamma law,
  of density `(2v)^v / Γ(v) d^(v-1) e^{-2 v d}` on `d > 0` (`gammaMeasure v (2 * v)`, of rate
  `2 v`); and all of them are independent. The chiasma numbered `i` (from `0`, in order along the
  map) lies at `T 0 + ⋯ + T i`.
* The chiasma numbered `i` involves the sister chromatid `C i h` of each homolog `h`: the choices
  `C i` are measurable, uniform on `Fin 2 → Fin 2`, and independent of each other.
* The chromatid `G = (h, j)`, the sister chromatid `j` of the homolog `h`, that goes to the haploid
  product is uniform on `Fin 2 × Fin 2`.
* The chiasma positions are independent of the chromatid choices, and `G` is independent of both.
