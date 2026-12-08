# Synaptic Parameters

Synaptic parameters of the network. For each synapse type `c` (`true` = AMPA,
`false` = GABA) and receiving population `q` (`true` = pyramidal, `false` = interneurons),
a rise time `rise c q` and a decay time `decay c q` with `0 < rise c q < decay c q`;
for each presynaptic population `j` and postsynaptic population `q`, a nonnegative
recurrent efficacy `efficacy j q` (pyramidal cells make AMPA synapses, interneurons GABA
synapses); and for each postsynaptic population `q`, a nonnegative efficacy
`externalEfficacy q` of the external AMPA input.

## Sources

- A. Mazzoni, S. Panzeri, N. K. Logothetis, N. Brunel, PLoS Computational Biology 4(12) (2008), e1000239, Methods, Equations 2–5 and Tables 2–3; no numerical values are fixed here.
