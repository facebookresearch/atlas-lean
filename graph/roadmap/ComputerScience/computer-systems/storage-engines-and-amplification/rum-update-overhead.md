# Update overhead in the RUM model

Consider one logical update to the base data on a single storage medium. Let $u$ be the size of that logical update and $w$ the combined size of all physical updates it causes. The latter counts changes to auxiliary data such as indexes as well as changes to the base data. The **update overhead** (write amplification) is

$$
\mathrm{UO} = \frac{w}{u}.
$$

This page takes both sizes to be nonnegative real numbers in the same unit and requires $u > 0$. It assigns no ratio to a logical update of size zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica, S. Idreos, A. Ailamaki and M. Callaghan, [*Designing Access Methods: The RUM Conjecture*](https://cs-people.bu.edu/mathan/publications/edbt16-athanassoulis.pdf), EDBT 2016, §2, PDF p. 2, opening paragraph and definition of UO; §4, PDF p. 4, opening of the discussion of the memory hierarchy for the single-medium assumption.
