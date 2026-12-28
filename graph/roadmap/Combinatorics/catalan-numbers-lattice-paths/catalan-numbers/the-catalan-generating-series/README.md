# The Catalan generating series

The Catalan generating series is the formal power series over the natural numbers whose coefficient of degree $n$ is the $n$th Catalan number $C_n$, where $C_0=1$ and $C_{n+1}=\sum_{i=0}^{n}C_i C_{n-i}$.

## Idea

Reading the first few coefficients gives $1,1,2,5,14$. Multiplication of series gathers all decompositions of a degree into two indices, the indexing pattern of the Catalan recursion.

## Statements

- [The Catalan generating series](the-catalan-generating-series.md) (`PowerSeries.catalanSeries`)
