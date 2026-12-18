# Weighted generating series for integer partitions

For a weight $f$ of a part size and its multiplicity with values in a commutative semiring, the coefficient of degree $n$ in the associated partition series is the sum over partitions of $n$ of the product of $f(i,m_i)$ over sizes $i$ occurring with positive multiplicity $m_i$.

## Idea

Only the sizes that occur contribute factors. Taking all weights equal to one turns the coefficient into the ordinary number of partitions.

## Statements

- [Products of weights over distinct part sizes](products-of-weights-over-distinct-part-sizes.md) (`Nat.Partition.coeff_genFun`)
