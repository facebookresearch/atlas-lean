# Ariola–Felleisen: the call-by-need lambda calculus

Lazy evaluation has an equational theory of its own: a calculus that delays and shares argument evaluation is confluent and agrees with call-by-name on which programs produce values.

**Theorem (Ariola and Felleisen, 1997).** Let $\lambda_{\mathrm{need}}$ be the calculus whose terms include let-bindings for delayed arguments and whose rules are the deferred substitution rules (dereferencing a variable only when its value is demanded, lifting bindings out of applications, and associating nested bindings). Then $\lambda_{\mathrm{need}}$ is confluent, it has a standard reduction relation implementing lazy evaluation with sharing, and it is operationally equivalent to call-by-name: for every closed term $M$, the standard reduction of $M$ terminates with an answer in $\lambda_{\mathrm{need}}$ if and only if $M$ reduces to an abstraction in the call-by-name lambda calculus, and then the two results have the same observable behaviour.

## Expansion

A formalization needs the syntax with explicit bindings, the notion of answer (an abstraction possibly wrapped by bindings), and evaluation contexts selecting the demanded variable. Confluence is proved by a parallel-reduction argument that handles the binding rules, and the standard reduction theorem identifies the deterministic strategy.

The comparison with call-by-name is proved by relating a need-reduction to a name-reduction that performs the same substitutions in a possibly different order, so the two strategies agree on termination and on the observable outcome, while the need calculus additionally never duplicates an unevaluated argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Terms with explicit bindings, answers, and demand-driven evaluation contexts.
- Parallel reduction for the need rules together with its diamond property.
- The correspondence between need derivations and name derivations that preserves termination and observable results.

## Depends on

- [Eval](eval.md)
- [Launchbury's natural semantics for lazy evaluation](../abstract-machines-and-equivalence/launchbury-s-natural-semantics-for-lazy.md)

## Proof depends on

- [Eval](eval.md)
- [Launchbury's natural semantics for lazy evaluation](../abstract-machines-and-equivalence/launchbury-s-natural-semantics-for-lazy.md)
- [The standardization theorem](../../type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/standardization-theorem.md)

## Sources

- Z. M. Ariola and M. Felleisen, The call-by-need lambda calculus, Journal of Functional Programming 7(3) (1997), 265–301, [https://doi.org/10.1017/s0956796897002724](https://doi.org/10.1017/s0956796897002724) (main theorems).
