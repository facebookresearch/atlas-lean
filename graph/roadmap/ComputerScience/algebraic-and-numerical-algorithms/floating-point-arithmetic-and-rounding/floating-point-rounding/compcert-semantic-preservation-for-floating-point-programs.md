# Semantic preservation for floating-point programs in CompCert

Boldo, Jourdan, Leroy and Melquiond state the floating-point part of the correctness of the verified C compiler CompCert
as follows.

**Source language.** CompCert C, whose floating-point semantics, from CompCert 2.4 on, is the following minimal-precision
semantics. The types `float` and `double` are IEEE 754 binary32 and binary64, and `long double` is unsupported or
binary64. Every conversion to a floating-point type, explicit or implicit, rounds to that type. Reassociation of
floating-point operations and contraction of several operations into one, such as a multiply and an add into a fused
multiply-add, are prohibited; fused multiply-adds are available only as built-in functions that the programmer calls
explicitly. Every intermediate result is computed at the precision of its static type, the greater of the precisions of
its arguments. All floating-point computations and literals round to nearest, ties to even, except conversions to
integers, which round toward zero, and the rounding mode cannot be changed at run time. The arithmetic is that of a Coq
formalization of IEEE 754 binary arithmetic, so it is performed as IEEE 754 prescribes.

**Target languages.** ARM (scalar VFP instructions), PowerPC and x86 (scalar SSE2 instructions) assembly, whose semantics
assume that the hardware implements IEEE 754 correctly; vector instructions and x87 extended-precision instructions are
not modelled.

**Observations.** A program's observable behaviours are normal termination, divergence and encountering an undefined
behaviour, each with the trace of the program's input/output operations: calls to input/output library functions and
accesses to volatile memory locations.

**Theorem (semantic preservation).** Let $S$ be a source program free of undefined behaviours. If CompCert, invoked on
$S$, reports no compile-time error and produces executable code $E$, then every observable behaviour of $E$ is one of the
possible observable behaviours of $S$.

**Floating-point optimizations and NaN hypotheses.** The floating-point operations that CompCert evaluates at compile
time, in parsing literals and in [constant propagation](constant-folding-preserves-floating-point-results.md), use the
proved executable operations, so they do not depend on the host's arithmetic. CompCert's two floating-point rewritings,
in binary64, the division by a power of two $2^n$, $\lvert n \rvert < 1023$, replaced by the multiplication by $2^{-n}$, and the
multiplication by $2.0$ replaced by an addition $x \oplus x$, are proved correct; for a NaN argument the proofs need
hypotheses on the payloads that operations produce, which hold on the three target architectures.

## Depends on

- [Transition systems for operational semantics](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/transition-systems-for-operational-semantics.md)
- [Total IEEE-style operation semantics with special values and exceptions](total-ieee-style-operation-semantics-with-special-values-and.md)
- [Bit-for-bit and NaN-equivalent floating-point results](bit-for-bit-and-nan-equivalent-floating-point-results.md)

## Sources

- S. Boldo, J.-H. Jourdan, X. Leroy and G. Melquiond, "Verified Compilation of Floating-Point Computations", *Journal of Automated Reasoning* 54(2), 2015: Sec. 3.3, pp. 11–12 (the CompCert C semantics for floating-point computations); Sec. 4, Theorem 1 and the
  observable behaviours before it, p. 12; Sec. 6, p. 18 (source and target semantics); Sec. 6.1, pp. 18–19 (compile-time
  computations); and Sec. 6.2, pp. 20–21 (rewritings (1)–(3) and their NaN payload hypotheses). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
