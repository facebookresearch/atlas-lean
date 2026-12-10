# Rotate

Left rotation by an arbitrary natural offset; the position of each letter is reduced modulo
`m`. For `i < m` this reads the suffix at `i` followed by the length-`i` prefix.
