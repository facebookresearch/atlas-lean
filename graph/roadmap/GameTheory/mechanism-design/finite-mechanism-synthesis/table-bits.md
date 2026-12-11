# Table Bits

Size of a table: the sizes of its rows plus one per row, so an empty row counts `1`. This is a
structural size, not the length of the code; `tableBits_le_encRows` and `encRows_le` relate the
two.
