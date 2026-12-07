# Morgan calibration of the gamma renewal model of chiasma placement

In the gamma renewal
model with shape `v` (`IsGammaChiasmaModel`, after Wong, Wenger, Hartl and Wirth 2018), whose
renewal process is in equilibrium, on a bivalent of map length `ℓ` Morgans, and for every
chromatid `c`:
* the expected number of chiasmata in `[0, ℓ]` is `2 ℓ`: there are `2` chiasmata per Morgan;
* `c` is involved in each chiasma with probability `1 / 2`, independently of the other chiasmata
  and of the counting process of the chiasmata as a random path, so that the crossovers on `c`,
  the chiasmata that involve it, form the `1 / 2`-thinning of the chiasma process;
* the expected number of crossovers on `c` in `[0, ℓ]` is `ℓ`: there is `1` crossover per Morgan on
  each chromatid, the defining property of the Morgan.
