# Evaluate

For each tip i of the two-pass list, returns its mean μ_i, Q_i = w_i⁻¹ • H and Q_i (X i − μ_i),
where (μ_i, w_i) is the message reaching i; adds 1 + P² + P + P(2P − 1) operations per tip; H is not
counted.
