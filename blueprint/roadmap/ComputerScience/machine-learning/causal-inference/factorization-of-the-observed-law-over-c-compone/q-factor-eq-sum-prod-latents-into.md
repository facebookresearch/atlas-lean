# Q-factor as a truncated product over the reaching latents

For a Bayesian network whose
nodes take values in a finite nonempty set, with latent node set $L$, a set $H$ of observed nodes
and an observed assignment $v$, $Q[H](v) = \sum_{y} \prod_{j \in \mathrm{latentsInto}(H) \cup H}
P\big(y_j \mid y_{\mathrm{pa}(j)}\big)$, the sum over the full assignments $y$ that agree with the
extension of $v$ (`extendObs`) at every node outside the latents reaching $H$ (`latentsInto`): only
the coordinates of the latents reaching $H$ are summed.
