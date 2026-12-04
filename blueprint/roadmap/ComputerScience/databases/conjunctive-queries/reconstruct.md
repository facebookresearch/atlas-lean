# Head reconstruction

The head tuple of `Q` rebuilt from values `vals` of the head
variables, listed in the order `Q.headOrder`: a variable term takes the value of its variable,
so a repeated variable repeats its value, and a constant term is kept. A head variable without
a value in `vals` takes the default `0`.
