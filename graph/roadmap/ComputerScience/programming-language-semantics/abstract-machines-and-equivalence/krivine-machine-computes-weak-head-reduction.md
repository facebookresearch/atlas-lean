# The Krivine machine computes weak head reduction

Krivine's machine evaluates lambda terms by weak head reduction, that is, call-by-name reduction at the head without reducing under abstractions. Terms are compiled to a de Bruijn notation in which consecutive abstractions are grouped into a single $\lambda_n$ and a variable is a pair $\langle \nu, k\rangle$: the $k$-th variable of the $\lambda$-block $\nu$ levels up.

- **Environments and closures.** An environment is either empty or a finite sequence $(e, \varphi_1, \dots, \varphi_n)$, where $e$ is an environment and the $\varphi_i$ are closures. A closure is a pair $(t, e)$ of a term and an environment, and a stack is a finite sequence of closures.
- **States and steps.** A state is a triple $(t, e, \pi)$, and a step leads to the next state $(t', e', \pi')$:
    - if $t = (u)v$, then $t' = u$, $e' = e$ and $\pi' = (v, e).\pi$: push the argument closure;
    - if $t = \lambda_n u$ and the stack has at least $n$ entries $\varphi_1 \dots \varphi_n.\pi'$, then $t' = u$ and $e' = (e, \varphi_1, \dots, \varphi_n)$; otherwise the machine stops;
    - if $t = \langle \nu, k\rangle$, follow $\nu$ parent links from $e$ to $e_\nu = (e_{\nu+1}, (t_1, \varepsilon_1), \dots, (t_p, \varepsilon_p))$. If $k \le p$, continue with $t' = t_k$, $e' = \varepsilon_k$ and $\pi' = \pi$. The machine stops if an environment on the way is empty or $k > p$.
- **The value of a closure.** Each closure $(t, e)$ has a value $t[e]$, a closed term: substitute the values of the closures provided by $e$ for the free variables of $t$, and a fixed dummy constant where $e$ provides nothing. For a stack $\pi = (\varphi_1, \dots, \varphi_m)$ write $t[e]\bar\pi$ for $t[e]\,\bar\varphi_1 \cdots \bar\varphi_m$.

Consequently the machine computes weak head reduction correctly. If a closed term $t$ weak-head reduces to $a\,t_1 \cdots t_k$ with $a$ a constant, then running the compiled form of $t$ from the empty environment and the empty stack ends in $a$ applied to the compiled $t_1, \dots, t_k$.

The variable position $k$ in $\langle\nu,k\rangle$ starts at one. It corresponds to slot $k-1$ in the linked definitions.

## Depends on

- [Term](term.md)
- [Closed](closed.md)
- [Closure](closure.md)
- [Env](env.md)
- [State](state.md)
- [Lookup](lookup.md)
- [Step](step.md)
- [Decode](decode.md)
- [Decode](decode-3.md)
- [Head Step](head-step.md)

## Proof depends on

- [Pushing a Krivine argument preserves the decoded term](krivine-machine-correctness/application.md)
- [A successful Krivine lookup preserves the decoded term](krivine-machine-correctness/variable.md)
- [A Krivine abstraction step contracts one head block](krivine-machine-correctness/abstraction.md)

## Expansion

This page becomes ready once the passage from single steps to whole runs is recorded as pages and linked here. The three linked results give a forward simulation of one machine step at a time; they do not by themselves give the conclusion above. A good expansion states:

- that the execution of the compiled term from the empty environment and the empty stack ends, and that its decoded terms along the run form a weak head reduction sequence;
- how the final state compares with $a$ applied to the compiled $t_1,\dots,t_k$, distinguishing decoding from regrouping: decoding can produce adjacent abstraction blocks that compilation groups into one, so the comparison is between the underlying lambda terms, not a literal equality of raw grouped terms.

## Sources

- J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf), author copy dated 4 October 2006, §2, pp. 5–7 for compilation, reduction, states, execution and decoding; p. 8 for Theorem 3 and the correctness remark immediately after it.
- Published version: *Higher-Order and Symbolic Computation* 20(3) (2007), [199–207](https://doi.org/10.1007/s10990-007-9018-9) (not read; unverified).
