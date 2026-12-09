# `Q` at a level

For a real `S`, `levelQ S = alaeiQ (levelPrice S)` if `S > 0` and `0`
otherwise. For `S > 0` it is the source's `Q` at the price of level `S`. At `S = 0` the value `0`
stands for the source's limit `Q(∞) = 0` (`tendsto_alaeiQ`). The real-valued fallback price here
is `levelPrice 0 = 2`, with `alaeiQ 2 > 0`, not `levelQ 0`. For `S < 0` the value `0` is a
convention.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, proof of Lemma 3.7 (`V(∞) = Q(∞) = 0`, with `v̄₁ = ∞`) and the existence of `p* = Q⁻¹(1)` (`Q(∞) = 0`).
