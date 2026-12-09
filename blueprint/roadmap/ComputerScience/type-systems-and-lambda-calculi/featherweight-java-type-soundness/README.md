# Featherweight Java type soundness

Featherweight Java: its core calculus and the proof of its type soundness.

- [Featherweight Java core](featherweight-java-core/README.md)

## Stuck casts

- [Cast Stuck](cast-stuck.md)
- [Args Cast Stuck](args-cast-stuck.md)

## Normal forms

- [Not step](not-step.md)
- [Not args Step](not-args-step.md)
- [Not value](not-value.md)
- [Not args Value](not-args-value.md)
- [Not step](not-step-2.md)
- [Not args Step](not-args-step-2.md)

## Inversion and lookup

- [Length eq](length-eq.md)
- [New inv](new-inv.md)
- [Fld inv](fld-inv.md)
- [Invk inv](invk-inv.md)
- [Cast inv](cast-inv.md)
- [Field Value typing](field-value-typing.md)
- [Exists field Value](exists-field-value.md)
- [Recast](recast.md)

## Redex facts (TOPLAS Theorem 2.4.2)

- [TOPLAS Theorem 2.4.2 (1)](fields-of-fld-new.md)
- [TOPLAS Theorem 2.4.2 (2)](mbody-of-invk-new.md)

## Subject reduction (TOPLAS Theorem 2.4.1)

- [Subject reduction for the call-by-value `Step`](subject-reduction.md)
- [Subject reduction for argument lists under the call-by-value `ArgsStep`](subject-reduction-2.md)
- [Multi-step subject reduction for the call-by-value `Steps`](subject-reduction-steps.md)

## Progress

- [Progress for the call-by-value `Step`, modulo failed casts](progress.md)
- [Progress for argument lists under the call-by-value `ArgsStep`](progress-2.md)

## Type soundness (TOPLAS Theorem 2.4.3)

- [Type soundness for the call-by-value `Step`](soundness.md)
