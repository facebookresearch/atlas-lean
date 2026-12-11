# Calcium

The rectified calcium $c(t) = \max\bigl(0, \sum_{t_j < t} h(t - t_j) + n_i(t)\bigr)$, where
$h$ is `spikeKernel τr τd`, the $t_j$ are the spike times and $n_i$ is the internal noise. Indexed
spikes retain multiplicity; internal noise is added before rectification.
