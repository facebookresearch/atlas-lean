# Failure reachability with algebraic effects

Fix a signature of $r$ operations and the choice of shallow or deep handling. An instance is a finite closed expression $M$ of Boolean PCF with these effects, typable in the empty context at $\mathbf{unit}$ or $\mathbf{bool}$. It is a yes-instance precisely when

$$
M\to^*\mathbf{fail}.
$$

The sequence may be empty. Neither an unhandled operation nor a value counts as failure.

**Input convention.** Use natural numbers in binary, most significant bit first. Remove the leading $1$ of a positive number and parse one prefix tree. Each field $k\ge 0$ is $k$ ones followed by a zero. Begin each node with a tag field, followed by the fields and subtrees below:

- $0,1,2,3$: respectively $\mathbf{fail}$, $()$, $\mathbf{true}$, $\mathbf{false}$, with no children;
- $4$: variable, with one de Bruijn index field counting from zero at the innermost binder;
- $5$: abstraction, with its body;
- $6$: application, with function and argument;
- $7$: recursive function, with its body. The argument has index zero and the function index one;
- $8$: conditional, with guard, then branch and else branch;
- $9$: operation, with a name index field $i$ from $1$ to $r$, then operand and continuation;
- $10$: handling, with the handled term, return body and $r$ operation bodies in signature order. In a return body the returned value has index zero; in an operation body the resumption has index zero and the operand index one.

Reject zero, incomplete parses, leftover bits, out-of-range indices and trees that are not instances. The signature and choice of semantics are fixed parameters, not part of the code.

## Depends on

- [Boolean PCF with algebraic operations and handlers](language.md)
- [Reduction with shallow or deep handlers](reduction.md)
- [Expressions of Boolean PCF](../expr.md)
- [Base types of Boolean PCF](../base-ty.md)
- [Unit](../unit.md)
- [Bool](../bool.md)
- [Typing of Boolean PCF](../has-type.md)
- [Programs of Boolean PCF](../is-program.md)
- [Boolean PCF and its reachability problem](../boolean-pcf-and-its-reachability-problem.md)
- [Multi-step reduction](../steps.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, Definition 2.1, p. 3 (instances and target), §3.2, Figures 3–4, pp. 6–7 (extended typing and steps). The prefix code specifies how the finite terms are presented here. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
