# Read overhead in the RUM model

For one retrieval on a single storage medium, let $q$ be the size of the base data retrieved and $r$ the total volume read by the access method. The latter counts all the base data read, not just the part requested, and includes reads of auxiliary data such as index entries. The **read overhead** (read amplification) is

$$
\mathrm{RO} = \frac{r}{q}.
$$

This page takes both sizes to be nonnegative real numbers in the same unit and requires $q > 0$. It assigns no ratio to a query that retrieves no data.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica, S. Idreos, A. Ailamaki and M. Callaghan, [*Designing Access Methods: The RUM Conjecture*](https://cs-people.bu.edu/mathan/publications/edbt16-athanassoulis.pdf), EDBT 2016, §2, PDF p. 2, opening paragraph and definition of RO; §4, PDF p. 4, opening of the discussion of the memory hierarchy for the single-medium assumption.
