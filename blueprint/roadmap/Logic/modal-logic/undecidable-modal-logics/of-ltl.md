# Of LTL

Embed the stock future LTL syntax with spatial tests as atoms.

CSLib's until admits a witness at the current time and requires the left operand at the current
point for a later witness. The translation makes both cases explicit rather than identifying it
with the paper's strict until. A supplied term provides the Boolean expression for `top`.
