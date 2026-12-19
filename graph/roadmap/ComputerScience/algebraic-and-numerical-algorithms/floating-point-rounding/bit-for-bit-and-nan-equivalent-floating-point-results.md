# Bit-for-bit and NaN-equivalent floating-point results

Let $F$ be a binary floating-point format whose values are the signed zeros, the signed infinities, the nonzero finite
numbers and the NaNs, a NaN carrying a sign bit and a payload. When a transformed program is checked against the original
one, two values of $F$ are compared in one of two ways:

- **bit for bit:** they are the same value of $F$, with the same sign bit, and two NaNs also have the same payload. For
  NaN results this comparison is meaningful only when the semantics fixes the sign and the payload that each operation
  gives its result;
- **modulo NaN equivalence:** they are the same value, or both are NaNs, whatever their signs and payloads, as in a
  canonical-NaN model in which all NaNs are identified.

Both comparisons distinguish $+0$ from $-0$, and they agree on values that are not NaNs. The pages on the semantics preservation of
floating-point compilation use these two comparisons.

## Depends on

- [Binary floating-point format](binary-format.md)

## Sources

- S. Boldo, J.-H. Jourdan, X. Leroy and G. Melquiond, "Verified Compilation of Floating-Point Computations", *Journal of Automated Reasoning* 54(2), 2015, Sec. 5.1, p. 15 (zeros and infinities carry their sign, a NaN carries both a sign and a payload), Sec. 5.2,
  p. 15 (the standard fixes when a NaN is produced, "but not what its sign nor its payload are", and CompCert
  parametrizes each arithmetic operator by the function that computes them), and
  Sec. 6.2, p. 21 (correctness for a NaN argument needs hypotheses on the payloads that operations produce; rewritings
  that produce NaNs of different signs). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
