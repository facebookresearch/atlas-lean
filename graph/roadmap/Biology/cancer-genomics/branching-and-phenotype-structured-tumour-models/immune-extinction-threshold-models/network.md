# Reaction network of the immunotherapy model

For each event, the individuals it consumes
(`src`) and those present after it (`prod`), as count vectors over the traits.

* `birth g p`: `(g, p) → 2 (g, p)`; `mutation g p g' p'`: `(g, p) → (g, p) + (g', p')`;
* `death g p`: `(g, p) → ∅`; `kill z g p`: `(g, p) + z → z + ∑_w ℓ^kill_w(z, p) w`;
* `switch g p p'`: `(g, p) → (g, p')`;
* `tcellBirth z`: `z → 2 z`; `tcellDeath z`: `z → ∅`;
* `stimulation z g p`: `z + (g, p) → 2 z + (g, p) + ∑_w ℓ^prod_w(z, p) w`;
* `decay w`: `w → ∅`.

## Sources

- Baar et al. (2016), Section 2.2, generator (2.3) (numbering of the preprint arXiv:1505.00452v3).
