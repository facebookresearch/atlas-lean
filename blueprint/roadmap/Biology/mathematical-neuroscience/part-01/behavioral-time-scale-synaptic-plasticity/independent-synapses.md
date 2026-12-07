# Independent Synapses

Independent-synapse estimate for a fixed cue gate. For `M ≥ 1` stored items, a cue with `d`
active coordinates and cue gate `b`: the product law on `{0,1}^d` of independent Bernoulli bits of
rate `f_w * θ_b`, where `θ_true = (1 + (1 - f_p f_q)^(M-1))/2` and
`θ_false = (1 - (1 - f_p f_q)^(M-1))/2`. For a present connection these are the exact marginal
probabilities of the shared-gate model's final synapses
(`Domains.Biology.Neuroscience.BinaryBTSP.present_fixed_cue`), and the independent mask gives the
factor `f_w`.
