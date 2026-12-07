# Pullback Charted Space

Given a local homeomorphism `π : X → M` into a charted space `M` modelled on `H`, this is a
charted space structure on `X` modelled on `H`. For each `x : X`, let `V_x` be the target of the
local inverse `IsLocalHomeomorph.localInverseAt x`, an open neighbourhood of `x` on which `π` is
injective. The chart at `x` is the restriction of `π` to `V_x` followed by `chartAt H (π x)`, and
the atlas consists of these charts for all `x`.
