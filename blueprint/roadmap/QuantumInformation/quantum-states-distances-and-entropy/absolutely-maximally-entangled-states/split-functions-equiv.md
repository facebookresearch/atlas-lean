# Split Functions Equiv

For an arbitrary index type `ι`, a function `ι → Fin 10` is the same thing as a pair of
functions `ι → ZMod 2` and `ι → ZMod 5`, split pointwise by `bitPart` and `quintPart`.
