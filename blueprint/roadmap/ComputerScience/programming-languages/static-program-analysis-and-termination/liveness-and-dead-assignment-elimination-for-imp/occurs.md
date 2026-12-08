# Variables of an IMP arithmetic expression

`AExp.Occurs x a` means that the
natural-number variable identifier `x` is a variable leaf of `a`. Constants have no variables;
addition, subtraction, and multiplication take the union of their operands' variables.
