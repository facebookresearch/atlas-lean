# Decode

Decode a term in an environment. Preserve a variable of depth `d` if `d < cutoff`;
otherwise take the value of the closure at depth `d - cutoff` and the variable's slot, or the
dummy constant if lookup fails. Each abstraction increases the cutoff by one; the default
cutoff `0` starts with no enclosing blocks in scope.
