# Memory overhead in the RUM model

For an access method on a single storage medium, let $b$ be the space occupied by the base data alone and $s$ the total space occupied by the base data and any auxiliary data the method stores. The **memory overhead** (space amplification) is

$$
\mathrm{MO} = \frac{s}{b}.
$$

This page measures both amounts of space as nonnegative real numbers in the same unit. It allows storage without auxiliary data but requires $b > 0$, leaving the ratio undefined when the base data occupy no space.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica, S. Idreos, A. Ailamaki and M. Callaghan, [*Designing Access Methods: The RUM Conjecture*](https://cs-people.bu.edu/mathan/publications/edbt16-athanassoulis.pdf), EDBT 2016, §2, PDF p. 2, opening paragraph and definition of MO; §2, PDF p. 3, dense array in Proposition 3; §4, PDF p. 4, opening of the discussion of the memory hierarchy for the single-medium assumption.
