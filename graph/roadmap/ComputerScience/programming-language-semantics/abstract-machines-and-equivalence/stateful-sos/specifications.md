# Stateful SOS specifications and their transitions

Let $S$ be a countable set of states. A signature $\Sigma$ assigns a natural number, the arity, to each operation symbol. Use terms over these symbols with distinct variables $x_j,y_j$ for $j\ge 1$. A program is a closed term. Symbols of arity zero are constants.

There are two kinds of literals, with states $s,t$ and terms $p,q$:

- $s,p\to t,q$ outputs $t$ and continues with $q$;
- $s,p\downarrow t$ outputs $t$ and stops.

For a symbol $f$ of arity $n$, a rule has one premise for each $1\le j\le n$, either $s,x_j\to t_j,y_j$ or $s,x_j\downarrow t_j$. The conclusion starts from $s,f(x_1,\ldots,x_n)$. It may stop or continue; its continuation may use only the $x_j$ and those $y_j$ whose premises continue.

The **trigger** consists of $s$ and the ordered list of the $n$ output states $t_j$, each paired with the kind of its premise. A **stateful SOS specification** gives exactly one rule for each symbol and each trigger of its arity, including triggers that no programs realise. For a constant the list is empty.

To take one step of $f(p_1,\ldots,p_n)$, take one step of each $p_j$ from the same $s$. Use the resulting trigger to select the rule. Keep its output state and, if it continues, substitute $p_j$ for $x_j$ and the continuation of $p_j$ for each available $y_j$ in the target. This defines the step by recursion on the program.

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Proof depends on

None.

## Sources

- S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat, [*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30), FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3 (rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions).
