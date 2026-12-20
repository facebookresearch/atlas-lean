# Floor div le shannon Entropy

Backwards `α`-efficiency forces entropy at least `⌊n / (48 * α)⌋` in nats.
The factor `Real.log 2` converts Shannon entropy in bits to nats. For `n = 0`, Lean's
totalized division gives a zero lower bound even at `α = 0`.
