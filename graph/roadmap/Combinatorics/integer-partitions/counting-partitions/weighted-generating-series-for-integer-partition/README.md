# Weighted generating series for integer partitions

For a weight $f$ of a part size and its multiplicity with values in a commutative semiring, the coefficient of degree $n$ in the associated partition series is the sum over partitions of $n$ of the product of $f(i,m_i)$ over sizes $i$ occurring with positive multiplicity $m_i$.

## Idea

Only the sizes that occur contribute factors. When all weights are one, each partition contributes one to the sum in the coefficient semiring. For example, $2$ has two partitions, so the degree-two coefficient is $2$ over $\mathbb N$ but $0$ over $\mathbb F_2$.

## Statements

- [Products of weights over distinct part sizes](products-of-weights-over-distinct-part-sizes.md) (`Nat.Partition.coeff_genFun`)
