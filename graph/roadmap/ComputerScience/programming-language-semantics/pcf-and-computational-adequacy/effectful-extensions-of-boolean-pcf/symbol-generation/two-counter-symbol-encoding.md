# Encoding two counters by generated symbols

Let $P$ be a deterministic two-register Minsky program on labels $0,\ldots,m$ with $m\ge 0$. Each label has an increment or a zero-test with conditional decrement, with all targets in this range, or has no instruction and is then a halt label. Number the two counters 0 and 1.

The translation $P^\dagger$ into $\mathrm{BPCF}_{\mathrm{sym}}$ first binds $a$ to $\mathbf{gensym}()$. This is the symbol for zero. Within its scope, define mutually recursive functions $f_i$ for all labels $i$ and start with $f_0\,(\lambda z.a)\,a\,a$. Each $f_i$ takes a predecessor function $d:\mathbf{sym}\to\mathbf{sym}$ followed by two symbols $c_0,c_1$ for the counters. By convention here, the common result type of the $f_i$ is $\mathbf{unit}$.

The body of $f_i$ is determined by the instruction at $i$. Write $c[j:=u]$ for the two arguments $c_0,c_1$ with argument $j$ replaced by $u$, where $j\in\{0,1\}$.

- **Halt:** the body is $\mathbf{fail}$.
- **Increment counter $j$ and go to $k$:** bind $y$ to $\mathbf{gensym}()$, then call $f_k\,d'\,c[j:=y]$, where

    $$
    d'=\lambda z.\,\mathbf{if}\ z=y\ \mathbf{then}\ c_j\ \mathbf{else}\ d\,z.
    $$

    The closure captures the old $c_j$. Different increments can give distinct symbols for the same positive number.
- **Test counter $j$, going to $k$ on zero and to $r$ after decrement otherwise:** use the test $c_j=a$. Its true branch is $f_k\,d\,c_0\,c_1$ and its false branch is $f_r\,d\,c[j:=d\,c_j]$.

**Notation here.** The two arguments in $c[j:=u]$ are passed separately. The zero test and the source's pair-returning increment are written inline, not as additional primitives or product types. Bindings and mutual recursion use the derived forms of §2.1, with fresh bound variables.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Boolean PCF with symbol generation](boolean-pcf-with-symbol-generation.md)
- [Expressions of Boolean PCF](../expr.md)
- [Unit](../unit.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, p. 3 (derived bindings and recursion), §2.2, Definition 2.2, p. 4 (instruction set), and §3.3, p. 9 (the translation and representation of numbers). The arXiv listing (read 20 December 2026) states the paper was published as [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
