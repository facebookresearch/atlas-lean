# Latents reaching the two sides of a split are disjoint

For a Bayesian network with latent
node set $L$, let $T \subseteq H$ be sets of observed nodes such that no bidirected edge of the
latent projection joins a node of $T$ to a node of $H \setminus T$. Then the latents reaching $T$
and the latents reaching $H \setminus T$ (`latentsInto`) are disjoint sets.
