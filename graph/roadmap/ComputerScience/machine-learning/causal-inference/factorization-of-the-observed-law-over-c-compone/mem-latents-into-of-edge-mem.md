# Latent parents of the reaching latents stay among them

For a Bayesian network with latent
node set $L$ and a set $H$ of observed nodes, if a latent node $l \in L$ has a directed edge
$l \to j$ into a node $j$ that lies in $H$ or among the latents reaching $H$ (`latentsInto`), then
$l$ is itself among the latents reaching $H$.
