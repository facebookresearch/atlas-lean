# Eval

Natural-number semantics of the word operations for word size `w`: every result is reduced
modulo `2 ^ w`. Subtraction saturates at zero; division and remainder by zero give zero; a shift
by `b ≥ w` gives zero; `and`, `or` and `xor` are bitwise.
