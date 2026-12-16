# Independence-model likelihood from alteration frequencies

**Independence-model likelihood from alteration frequencies** (Szczurek and Beerenwinkel,
equation (4)). For a data matrix `Y` with `N` rows and gene alteration frequencies `N_g`,
the independence-model likelihood is `∏_g q_g^{N_g} (1 - q_g)^{N - N_g}`, whose logarithm is the
source's `∑_g (N_g log q_g + (N - N_g) log (1 - q_g))` when it is positive.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Independence model", equation (4).
