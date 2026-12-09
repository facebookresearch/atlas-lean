# Saturate

Starting from `A`, repeatedly add edges justified by one rule and a path in the current
transition table. Stop at equality or when a fuel counter of size `|P ⊕ Q|² |Γ|` is used up.
The result keeps the same states and final states; the bound suffices to reach a fixed point.
