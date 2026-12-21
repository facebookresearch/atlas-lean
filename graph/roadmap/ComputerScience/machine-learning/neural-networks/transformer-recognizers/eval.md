# Evaluation of a feedforward ReLU network

An affine network maps `x` to `W x + b`; a
network that starts with a hidden layer maps `x` to the rest of the network evaluated at
`max (W x + b) 0`, the ReLU taken coordinatewise.
