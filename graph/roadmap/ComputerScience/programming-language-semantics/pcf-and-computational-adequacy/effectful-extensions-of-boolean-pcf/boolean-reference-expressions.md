# Expressions of Boolean PCF with Boolean references

In $\mathrm{BPCF}^{\mathrm{ref}}$, use the expression grammar of Boolean PCF with three more alternatives:

$$
M ::= \cdots \mid \mathbf{ref}\ M \mid {!M} \mid M_1 := M_2 .
$$

These forms allocate a Boolean cell, read a cell and write a cell, respectively. The extension is recursive: every expression position, including a function body, admits the new forms. None binds a variable or is a value. The value grammar for source expressions is unchanged, with function bodies taken from the extended grammar.

## Depends on

- [Expressions of Boolean PCF](expr.md)
- [Values of Boolean PCF](is-value.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, [*On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*](https://arxiv.org/abs/2411.06086v2), arXiv:2411.06086v2 (2025), §2.1, p. 2 (expression and value grammars), and §3.4, pp. 9–10 (added expressions and their operations). The listing identifies the journal edition as [*Proc. ACM Program. Lang.* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
