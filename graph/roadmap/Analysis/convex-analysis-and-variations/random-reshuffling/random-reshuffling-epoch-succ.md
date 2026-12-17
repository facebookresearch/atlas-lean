# Component gradient step in a prescribed epoch

At each `i : Fin n`, the next prefix is
obtained from the current prefix by subtracting `γ` times the gradient of component `π i` at that
current prefix.
