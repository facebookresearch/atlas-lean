# Undecodable edges

Let $r$ be a list of bits on which the edge-list decoder fails. Then
for every Boolean state $v$ and all clean stack contents $S$ in which stack $X$ holds the bit
symbols of $r$, within at most $720 |r| + 3$ steps the BINARY CSP emitter goes from label
$\mathrm{ed}$ with state $v$ and stacks $S$ to label $\mathrm{bad}$ with some state and some stacks
in which $O$ is unchanged.
