# Addresses

Requested word addresses in operation order, starting with the queue state `s`: an operation
whose `step` accesses offset `off` contributes the address `base + off`. The result is `none` if
any operation is illegal.
