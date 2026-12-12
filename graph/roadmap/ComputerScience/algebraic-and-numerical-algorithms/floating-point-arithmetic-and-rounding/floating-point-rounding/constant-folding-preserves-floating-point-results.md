# Constant folding preserves floating-point results

Consider a semantics in which each floating-point operation of a program is a single IEEE operation in a fixed format,
correctly rounded to nearest, ties to even, a rounding mode the program cannot change at run time, with fixed conventions
for the sign and payload of NaN results. Replacing an operation whose operands are constants by its result, computed at
compile time by the same correctly rounded operation, rounding to nearest with the same NaN conventions, leaves every
result of the program unchanged bit for bit, provided that status flags are unobserved and no traps occur.

If the program can change the rounding mode at run time, or observes the flags, the replacement can change its behaviour:
run-time conversion of $10^{-40}$ to binary can depend on the rounding mode and raise the inexact flag. Compile-time conversion need not reproduce these effects.

## Depends on

- [Total IEEE-style operation semantics with special values and exceptions](total-ieee-style-operation-semantics-with-special-values-and.md)
- [Bit-for-bit and NaN-equivalent floating-point results](bit-for-bit-and-nan-equivalent-floating-point-results.md)

## Sources

- S. Boldo, J.-H. Jourdan, X. Leroy and G. Melquiond, "Verified Compilation of Floating-Point Computations", *Journal of Automated Reasoning* 54(2), 2015, Sec. 6.1, pp. 18–19, and its footnote 5 (constant propagation evaluated by the proved executable operations,
  independent of the host's arithmetic, preserves the semantics of the source program, whose rounding mode cannot be
  changed at run time). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
- D. Goldberg, "What Every Computer Scientist Should Know About Floating-Point Arithmetic", *ACM Computing Surveys*
  23(1), 1991, Sec. 3.2.3 (Optimizers), pp. 34–35 (an inexact constant converted at compile time depends on the rounding
  mode and should raise the inexact flag; exactly representable constants can be converted safely).
  <https://www.cs.tufts.edu/comp/40/docs/WhatEveryComputerScientistShouldKnowAboutFloatingPointArithmetic.pdf>
