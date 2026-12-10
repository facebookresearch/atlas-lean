# Count Component

Add-one smoothing: $(c_x + 1)/(N + d)$, where $c_x$ is the number of simulations whose segment
count on chromosome $i$ falls in the category of $x$, $N$ is `samples.length` and $d$ is
`seenCounts.card + 1`. The unseen category has no simulated observations.
