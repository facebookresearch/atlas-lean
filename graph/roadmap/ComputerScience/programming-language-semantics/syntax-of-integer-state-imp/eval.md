# Arithmetic evaluation in integer-state IMP

In a state `s : String → Int`, constants
retain their values, variables `x` have value `s x`, and sums and products combine the two operand
values by integer addition and multiplication. Quotients use integer floor division, including for
negative divisors, and are zero at divisor zero (Haslbeck and Nipkow, AFP §1.1, `aval`).
