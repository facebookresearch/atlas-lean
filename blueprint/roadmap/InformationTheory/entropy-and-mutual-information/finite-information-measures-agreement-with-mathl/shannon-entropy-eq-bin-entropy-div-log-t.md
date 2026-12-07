# Entropy of a law on two outcomes

For a probability mass function $r$ on `Bool`, the
Shannon entropy of $r$ in bits is $h(r(\mathrm{true})) / \ln 2$, where
$h(t) = -t \ln t - (1 - t) \ln (1 - t)$ is Mathlib's binary entropy function in nats.
