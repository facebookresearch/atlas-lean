# Bit-for-bit and NaN-equivalent floating-point results

Let $F$ be a binary floating-point format whose values are the signed zeros, the signed infinities, the nonzero finite
numbers and the NaNs. For NaNs, use “payload” here to include the quiet/signalling bit as well as the remaining
fraction bits. Compare the original and transformed results in either of two ways:

- **bit for bit:** the encodings agree in every bit. For two NaNs this includes the sign, the quiet/signalling bit
  and every other payload bit. This comparison of NaN results requires semantics that specifies the complete
  encoding produced by each operation;
- **modulo NaN equivalence:** they are the same value, or both are NaNs, whatever their signs and payloads, as in a
  canonical-NaN model in which all NaNs are identified.

Both comparisons distinguish $+0$ from $-0$, and they agree on values that are not NaNs. The pages on the semantics preservation of
floating-point compilation use these two comparisons.

## Depends on

- [Binary floating-point format](binary-format.md)

## Sources

- S. Boldo, J.-H. Jourdan, X. Leroy and G. Melquiond, "Verified Compilation of Floating-Point Computations", *Journal of Automated Reasoning* 54(2), 2015, Sec. 5.1, p. 15 (zeros and infinities carry their sign, a NaN carries both a sign and a payload), Sec. 5.2,
  p. 15 (the standard fixes when a NaN is produced, but leaves its sign and payload unspecified, and CompCert
  parametrizes each arithmetic operator by the function that computes them), and
  Sec. 6.2, p. 21 (correctness for a NaN argument needs hypotheses on the payloads that operations produce; rewritings
  that produce NaNs of different signs). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
