# Input Bits le length

In the declared shape, the structural size is at most the code length. Off the shape this
can fail: empty utility rows beyond the declared count raise `inputBits` but emit no bits.
