# Guard types for translating a first-order quantifier

Use the distinguished marker $b=\bullet$ and the variables $p_1,p_2$ for each relation symbol $p$ in the dyadic encoding. Fix two further marker variables $o_1,o_2$ (written $\circ_1,\circ_2$ in the source). For a type $A$, write $A^b=A\to b$. The family $\mathcal U(A)$ consists of

- $(A^b\to p_i)\to o_1$ for each relation symbol $p$ and $i\in\{1,2\}$;
- $A^b\to o_2$.

For a finite list $A_1,\ldots,A_n$, the prefix $\mathcal U(A_1,\ldots,A_n)\Rightarrow B$ denotes $C_1\to\cdots\to C_k\to B$, where $C_1,\ldots,C_k$ enumerate the union of the families $\mathcal U(A_j)$. The translation of a universal quantifier on the individual variable $\alpha_i$ places this guard prefix for $X_i$ in front of the translated body, under universal type quantification.

## Depends on

- [Encoding a binary predicate as a System F type](dyadic-atom-encoding.md)

## Proof depends on

None (definition).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §3, p. 27:7, the definition of $\mathcal U$ and the quantifier clause preceding Proposition 1.
