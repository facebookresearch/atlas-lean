# Operand and index bounds of a run of `solveCore`

When the weight and value arrays store
the item weights and values, the run of `solveCore` on any profit array is within `wordBound`
of the profits read from that array. So a word RAM with separately indexed arrays whose words
hold `wordBound` runs `solveCore` without overflow.
