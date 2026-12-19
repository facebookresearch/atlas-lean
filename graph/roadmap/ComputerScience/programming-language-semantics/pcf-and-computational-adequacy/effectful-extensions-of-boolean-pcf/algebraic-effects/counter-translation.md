# Encoding two counters by algebraic operations

Let $P$ be a deterministic program with two natural-number registers and one instruction at each label $0,\ldots,m$ for $m\ge 0$. For $j\in\{0,1\}$ the instructions are:

- increment register $j$ and jump to $k$;
- test register $j$: if zero, jump to $k$ without changing it; otherwise decrement it and jump to $\ell$;
- halt, with no outgoing step.

The other register never changes in a step on $j$. All targets are labels. The start is $(0,0,0)$, giving the label and the two register contents.

Write $U=\mathbf{unit}$. Use operations $Z,S$ for shallow handlers and $Z,S,Z',S'$ for deep handlers, in those orders, each of type $U\to U$. The counter values of type $U\to U$ are represented by

$$
D_0=\lambda x.Z(x;\lambda y.y),\qquad D_{n+1}=\lambda x.S(x;D_n).
$$

The translation $T(P)$ defines mutually recursive functions $f_i:(U\to U)\to(U\to U)\to U$, one for each label, and starts with $f_0\,D_0\,D_0$. The two parameters of $f_i$ are $c_0,c_1$. Write $J_t$ for $f_t\,c_0\,c_1$ using the bindings in scope at the call. Use the following bodies:

- Halt: $\mathbf{fail}$.
- Increment: $\mathbf{let}\ c_j=\lambda x.S(x;c_j)\ \mathbf{in}\ J_k$, with the old binding on the right.
- Test: $\mathbf{with}\ H_i\ \mathbf{handle}\ (c_j\,())$ for shallow handlers, or $\mathbf{with}\ H_i\ \mathbf{handle}\ (\mathit{unwrap}\,c_j\,())$ for deep handlers.

All handlers below return their argument on ordinary return. An omitted operation $a$ has the forwarding clause $a(x;c)\mapsto a(x;c)$. The test handler $H_i$ has clauses

$$
A(x;c)\mapsto J_k,\qquad B(x;c_j)\mapsto J_\ell,
$$

where $(A,B)=(Z,S)$ for shallow and $(A,B)=(Z',S')$ for deep handling. Only the second clause rebinds the tested register to the resumption. The deep version uses

$$
\mathit{unwrap}=\lambda d.\lambda x.\mathbf{with}\ H_u\ \mathbf{handle}\ (d\,()).
$$

For $a\in\{Z,S\}$ and its primed copy $a'$, the two auxiliary handlers have clauses

$$
H_u:\ a(x;c)\mapsto a'(x;\lambda y.\mathbf{with}\ H_w\ \mathbf{handle}\ (c\,y)),
\qquad H_w:\ a'(x;c)\mapsto a(x;c).
$$

**Code convention.** After the leading $1$ of a positive binary integer, read $m$ and then $m+1$ instruction records in label order. Each field $k$ is $k$ ones and a zero. The records are $(0)$ for halt, $(1,j,k)$ for increment and $(2,j,k,\ell)$ for test. Reject zero, missing or extra bits, other tags and invalid register or label fields. No halt instruction is required.

For each handling choice define $F:\mathbb N\to\mathbb N$ on all codes. Send a rejected code to the reachability code of $()$ and a valid code to that of $T(P)$. Inline the abbreviations and expand mutual recursion in label order: bind each $f_i$ by a let to a recursive function binding itself and $c_0$, abstract $c_1$, then surround its instruction body with the mutually recursive block for the remaining labels. Expand these smaller blocks in the same way, omitting empty blocks. Use fresh bound names, replace lets by lambda applications and convert the tree to de Bruijn indices.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Boolean PCF with algebraic operations and handlers](language.md)
- [Failure reachability with algebraic effects](reachability.md)
- [Expressions of Boolean PCF](../expr.md)
- [Values of Boolean PCF](../is-value.md)
- [Unit](../unit.md)
- [Types of Boolean PCF](../ty.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, p. 3 (derived bindings), §2.2, Definitions 2.2–2.3, p. 4 (programs), §3.2, p. 6 (forwarding), §§3.2.1–3.2.2, pp. 7–8 (translations). The binary fields and the value on rejected codes are presentation conventions here. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
