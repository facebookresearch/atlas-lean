# CEK machine correctness for untyped terms after decoding

The target is to compare the value of a closed untyped lambda term with the
term obtained by decoding a returned CEK closure. A machine closure
$\langle u,e\rangle$ stores the body $u$ of an abstraction and an environment
$e$. Decoding should substitute the values represented by the entries of $e$
for the free variables of $\lambda.\,u$.

For a closed untyped term $t$ and a closed abstraction $v$, the question is
whether $t$ evaluates to $v$ by big-step call-by-value evaluation if and only
if the CEK machine, started on $t$ with empty environment and empty
continuation, reaches a state $\mathsf{ret}(c,\mathsf{mt})$ for some closure
$c$ that decodes to $v$, where $\mathsf{mt}$ is the empty continuation.

## Depends on

- [Untyped lambda terms for the CEK machine](../cek-machine/tm.md)
- [Well-scoped de Bruijn terms](../../type-systems-and-lambda-calculi/normalization-by-evaluation-and-binders/de-bruijn-and-locally-nameless-terms/scoped-at.md)
- [Closures of the CEK machine](../cek-machine/clos.md)
- [Continuations of the CEK machine](../cek-machine/kont.md)
- [States of the CEK machine](../cek-machine/state.md)
- [Transitions of the CEK machine](../cek-machine/step.md)
- [Big-step call-by-value evaluation of untyped lambda terms](untyped-call-by-value-evaluation.md)

## Related results

[The CEK machine implements call-by-value closure reduction](cek-closure-correctness.md)
compares the same returned closure on both sides, before decoding.

For closed simply typed inputs, see [Correctness on erasures](../cek-machine/correct.md).
For safety of the typed runs, see [The initial state is typed](../cek-machine/state-ty-inj.md),
[Preservation along runs](../cek-machine/steps.md) and [Progress](../cek-machine/progress.md).

## Expansion

- Give a sourced definition of decoding for untyped closures and environments, including how indices are treated under binders and when looking up a captured closure.
- Give a sourced equivalence for each closed input and each result value, with an existentially quantified returned closure on the machine side.

## Sources

- Małgorzata Biernacka and Olivier Danvy, [*A Concrete Framework for Environment Machines*](https://ii.uni.wroc.pl/~mabi/papers/biernacka-danvy-tocl06.pdf), ACM Transactions on Computational Logic 9(1), article 6 (2007), authors' copy dated 3 February 2006, §§2.4 and 4.2, pp. 7 and 17 (closed inputs and machine), and §4.3, Theorem 3, p. 18 (comparison at the level of closures only). The decoding proposal in §2.5, p. 8, and Theorem 4 on p. 18 are not used to settle the term-valued comparison.
- Yannick Forster and Gert Smolka, [*Call-by-Value Lambda Calculus as a Model of Computation in Coq*](https://www.ps.uni-saarland.de/Publications/documents/ForsterSmolka_2018_Computability-JAR.pdf), Journal of Automated Reasoning 63 (2019), §2 of the authors' copy, pp. 4 and 5 (substitution, closed terms and big-step evaluation).
- M. Felleisen and D. P. Friedman, "Control operators, the SECD-machine, and the lambda-calculus", *Formal Description of Programming Concepts III*, North-Holland, 1986 (not read; unverified).
- M. Felleisen, R. B. Findler and M. Flatt, *Semantics Engineering with PLT Redex*, MIT Press, 2009 (not read; unverified).
