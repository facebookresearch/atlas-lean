# Sample Program Fits

A program fits word size `w` when `16 ≤ 2 ^ w`, its length is below `2 ^ w`, every register
index and literal value in it is below `2 ^ w`, and every branch target is below the program
length.

Remark, not part of the definition: an instruction occupies at most five words, including its
opcode and operation tag.
