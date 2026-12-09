# Entropy of the full shift

For a countable group $G$, a finite nonempty alphabet $A$, and a [right Følner sequence](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md) $\mathcal F=(F_n)$, the [pattern entropy](pattern-entropy.md) of the full shift is

$$
h_{\mathcal F}(A^G)=\log|A|.
$$


## Proof sketch

Every pattern on $F_n$ extends to a configuration by filling the complement with a fixed letter of $A$. Thus $|(A^G)_{F_n}|=|A|^{|F_n|}$, and every normalized logarithm in the defining sequence equals $\log|A|$.

## Depends on

- [Pattern entropy along a Følner sequence](pattern-entropy.md)
- [Right Følner sequences](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md)

## Proof depends on

None beyond the finite product count and logarithm identities.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, immediately after equation (5.12).
