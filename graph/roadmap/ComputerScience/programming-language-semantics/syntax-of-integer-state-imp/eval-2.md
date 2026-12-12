# Boolean evaluation in integer-state IMP

In a state `s : String → Int`, Boolean constants
retain their values, negation and conjunction apply the corresponding Boolean operations, and an
arithmetic comparison is true exactly when the first operand evaluates to a strictly smaller integer
than the second (Haslbeck and Nipkow, AFP §1.2, `bval`).
