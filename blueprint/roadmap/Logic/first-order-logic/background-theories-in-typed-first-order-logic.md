# Background theories in typed first-order logic

Fix a many-sorted first-order signature $\Sigma$. Every function symbol has a finite list of argument sorts and a result sort; a constant has no arguments. A relation symbol has a finite list of argument sorts. A $\Sigma$-structure gives each sort a nonempty carrier, each function a total map of its declared sorts, and each relation a subset of the corresponding product. In a presentation with a distinguished Boolean sort, a predicate can instead be represented by its Boolean-valued characteristic function.

A **background theory** $T$ in the semantic convention is a class of $\Sigma$-structures. This page uses a nonempty class when specifying an intended synthesis background. The general SMT-LIB definition does not impose nonemptiness on the class: that restriction is distinct from the nonempty carrier required for *each sort of each structure*. A class need not be presented by a finite or computable list of axioms.

## Remarks

In a formula $\varphi$, variables carry sorts and a quantifier binds occurrences of its variable at that sort. A valuation assigns each free variable a value in its carrier, and a quantifier ranges over that carrier. Validity in $T$ means truth in **every** structure in $T$ under **every** such valuation, equivalently validity of the universal closure. In the synthesis specification, this is the convention for the free input variables after supplying the candidate function.

For a set $\Gamma$ of closed sentences, written as premises rather than built into an object-language connective, $\Gamma\models_T\varphi$ for a closed sentence $\varphi$ means that every $T$-structure satisfying all of $\Gamma$ satisfies $\varphi$. Validity is the case of empty premises. In contrast, a sentence is satisfiable modulo $T$ if at least one structure in $T$ satisfies it. None of these judgments asserts derivability in a proof calculus.

## Depends on

None. The conventions for the signature and its structures are given above.

## Proof depends on

None.

## Sources

- R. Alur et al., [“Syntax-Guided Synthesis”](https://rishabhmit.bitbucket.io/papers/fmcad13.pdf), *FMCAD* (2013), §II, “Background Theory” and “Correctness Specification,” Example 1, p. 2: typed signatures, intended symbol interpretations and universal closure of the inputs.
- C. Barrett, P. Fontaine and C. Tinelli, [*The SMT-LIB Standard*, version 2.6, release 2024-09-20](https://smt-lib.org/papers/smt-lib-reference-v2.6-r2024-09-20.pdf), §§5.2–5.3, Definitions 2, 4, 6, 8 and 10 (sorted symbols, carriers, Boolean values and valuation); §5.4, Definition 11, p. 81 (theory as a class of structures); Definition 13, p. 82 (satisfiability and entailment for sentences). The signature above uses the ordinary many-sorted fragment, not the full SMT-LIB syntax for datatypes or overloaded symbols.
