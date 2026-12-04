# Variables of an IMP Boolean expression

`BExp.Occurs x b` means that the
natural-number variable identifier `x` occurs in `b`. Truth constants have no variables;
negation preserves the operand's variables, and conjunction and the two arithmetic comparisons
use the union of both operands' variables, regardless of the operands' values.
