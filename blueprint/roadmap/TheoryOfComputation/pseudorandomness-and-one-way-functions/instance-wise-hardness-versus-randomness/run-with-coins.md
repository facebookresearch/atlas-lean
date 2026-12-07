# Run With Coins

Run a uniform binary multi-tape machine with one independent fair coin per step.
The two branches share their finite state space and tapes; `A false` supplies the
initial state. Halted configurations remain fixed, so unused coins are padding.
