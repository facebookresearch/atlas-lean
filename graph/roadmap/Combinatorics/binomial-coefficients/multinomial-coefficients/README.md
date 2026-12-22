# Multinomial coefficients

For a finite index set $S$ and natural multiplicities $m_i$, the multinomial coefficient is $(\sum_{i\in S}m_i)!/\prod_{i\in S}m_i!$, with natural-number division. A zero multiplicity contributes a denominator factor $0!=1$. If the index set is empty, the numerator is $0!$ and the empty product is $1$, giving $0!/1=1$.

## Idea

Imagine ordering individually labelled copies, then erasing the labels within each kind. Permuting the copies of any one kind does not change the resulting word.

## Statements

- [The factorial quotient for several multiplicities](the-factorial-quotient-for-several-multiplicitie.md) (`Nat.multinomial`)
