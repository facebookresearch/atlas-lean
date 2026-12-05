# Executions of verification commands

Consider a loop-free language over integer-valued variables. Expressions are total, side-effect-free first-order integer terms; tests are first-order formulas interpreted as total predicates on the current store. A command relates an initial store $s$ to outcomes: $\mathsf{ok}(t)$, success in a store $t$; $\mathsf{fail}$, a failed assertion; or $\mathsf{magic}$, a path discarded as infeasible. The last two are distinct, and neither continues execution. Writing $s[x\mapsto n]$ for $s$ with only $x$ changed to $n$, the outcome relation is defined by recursion on the command:

- `x := e` relates $s$ only to $\mathsf{ok}(s[x\mapsto v])$, where $v$ is the value of $e$ in $s$.
- `havoc x` relates $s$ to $\mathsf{ok}(s[x\mapsto n])$ for every integer $n$.
- `assert B` relates $s$ to $\mathsf{ok}(s)$ when $B$ is true in $s$, and to $\mathsf{fail}$ otherwise.
- `assume B` relates $s$ to $\mathsf{ok}(s)$ when $B$ is true in $s$, and to $\mathsf{magic}$ otherwise.
- `C; D` relates $s$ to $o$ when, for some store $m$, $C$ relates $s$ to $\mathsf{ok}(m)$ and $D$ relates $m$ to $o$; it also relates $s$ to $\mathsf{fail}$, or to $\mathsf{magic}$, when $C$ does.
- `C [] D`, a nondeterministic choice, relates $s$ to every outcome to which $C$ or $D$ relates $s$.

A command is safe from a given store if it does **not** relate that store to $\mathsf{fail}$. Safety does not require a successful execution: `assume false` is safe from every store, but `assert false` is safe from none. Order matters: `assert false; assume false` relates every store only to $\mathsf{fail}$, and `assume false; assert false` only to $\mathsf{magic}$. One successful choice does not make a command safe: `havoc x; assert x > 0` relates every store to successes and, through the choice $0$, to $\mathsf{fail}$. A postcondition constrains only successful final stores, the $t$ with $\mathsf{ok}(t)$ among the outcomes, in addition to this separate requirement of safety.

## Depends on

No separate prerequisites: the store, command forms and outcomes are specified above.

## Proof depends on

Definition only.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.1, “Guarded Commands”: syntax, execution failure, infeasibility and correctness. Here the variable sort is specialized to integers.
- Gaurav Parthasarathy, Peter Müller and Alexander J. Summers, [*Formally Validating a Practical Verification Condition Generator*](https://gauravpartha.ch/papers/boogie_certificates_cav21.pdf), CAV 2021, §3.1, nondeterministic assignment; §3.2, the failure state, the magic state and normal states, and traces that stop at a failing assertion or a false assumption; §3.3, the postcondition on normal final states. The command rules, in which every command maps the failure and magic states to themselves, are Fig. 10 in Appendix A.3 of the extended version, [arXiv:2105.14381v1](https://arxiv.org/abs/2105.14381v1).
