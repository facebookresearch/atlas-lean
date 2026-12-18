# Binary encoding of an FPTAS input

A binary encoding with individually framed items,
decoded given the end of the input, with the codecs of
`MathlibExt.Computability.BinaryNatEncoding`: the absolute value of the numerator and the
denominator of the accuracy (for $\varepsilon > 0$ the numerator itself), then the capacity, then
the list of (weight, value) pairs. The list has neither a count nor a terminator, so the encoding
is not self-delimiting: for the same accuracy and capacity, the encoding with no items is a strict
prefix of the encoding with one item.
