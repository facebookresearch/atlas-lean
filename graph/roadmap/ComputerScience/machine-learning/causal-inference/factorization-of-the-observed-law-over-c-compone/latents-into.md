# Latents reaching a set of observed nodes

For a Bayesian network with latent node set $L$
and a set $H$ of observed nodes, the latents reaching $H$ are the latent nodes $l \in L$ from which
some node of $H$ is reached by a latent path (`LatentPath`), a directed path of length at least one
whose internal vertices are all latent.
