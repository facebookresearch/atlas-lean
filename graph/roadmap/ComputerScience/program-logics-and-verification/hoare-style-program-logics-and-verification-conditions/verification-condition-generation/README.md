# Verification-condition generation

## Annotated commands

- [Annotated commands](acmd.md)

## Verification conditions

- [Erasing annotations](strip.md)
- [Precondition of an annotated command](pre.md)
- [Verification condition of an annotated command](vc.md)
- [Soundness of verification conditions](vc-sound.md)
- [Verification conditions yield valid Hoare triples](vc-valid.md)
- [Weakening the postcondition of an annotated command](pre-entails-vc.md)
- [Completeness of verification conditions for derivable triples](vc-complete.md)
- [Completeness of verification conditions for valid triples](vc-complete-of-valid.md)
- [Syntactic verification conditions](syntactic-verification-conditions.md)
- [Unannotated while commands](cmd.md)
- [Erasing annotations of properly annotated while commands](erase.md)
- [Derivability in Hoare logic over an assertion proof system](hoare-derivable.md)
- [Syntactic verification conditions are sufficient](syntactic-verification-conditions-are-sufficient.md)
- [Total-correctness verification conditions with variants](total-correctness-verification-conditions-with-variants.md)

## Soundness of Hoare logic over a first-order assertion language

- [Satisfaction after substitution for free variables](satisfaction-after-free-substitution.md)
- [Truth of a first-order Hoare triple for a while program](truth-of-first-order-while-triples.md)
- [Cook's derivations for the while fragment](cook-while-derivations.md)
- [Validity of Cook's axioms and rules for while programs](validity-of-cook-while-rules.md)
- [Soundness of first-order Hoare derivations for while programs](soundness-of-first-order-while-derivations.md)

## Verification with assertions, assumptions and havoc

- [Verification with assertions, assumptions and havoc](verification-commands/README.md)

## Verified programs

A binary search over arrays is verified through the verification conditions generated for its program.

- [Verified MiniImp binary search](verified-miniimp-binary-search/README.md)

## Syntactic verification conditions

- [Conditions for an assignment](conditions-assign.md)
- [Conditions for a conditional](conditions-ite.md)
- [Conditions for a while loop](conditions-while-loop.md)
- [Conditions for a sequence ending in an assignment](conditions-seq-assign.md)
- [Conditions for a sequence ending in an annotated nonassignment](conditions-seq.md)
- [Unique syntactic verification-condition generator](exists-unique-conditions.md)

## Verification Command Executions

- [Store](store.md)
- [Command](command.md)
- [Outcome](outcome.md)
- [Execution Semantics](execution-semantics.md)
- [Müller-Olm–Seidl computation of polynomial invariants](muller-olm-seidl-polynomial-invariants.md)
