# Pooling counts within a specimen

Pooling cells adds observations of the same feature. It does not average normalized profiles, and it does not create new specimens or donors.

For finite cell, feature and specimen sets $I,J,S$, let $C:I\times J\to\mathbb N$ be one count layer and $s:I\to S$ assign each cell to exactly one specimen. With the same feature labels and counting unit in every row, define the specimen-by-feature table and its row totals by

$$
 B_{uj}=\sum_{i:s(i)=u} C_{ij},\qquad T_u=\sum_{j\in J} B_{uj}.
$$

## Measurement remark

An empty group has zero counts, not an observed zero concentration. Keep a separate flag for an unmeasured specimen or feature; a missing value is not a count of zero.

## Idea and exercise

Fix a column and collect its entries by label. Summing over the labels restores the original column sum, because the fibers of a function partition the rows. Rows $(9,1),(1,1)$ from one specimen therefore give $(10,2)$ with total $12$. If the first row is assigned twice, its first entry is counted twice: the first-column total becomes $19$, not $10$. A cell's specimen and its specimen's donor are different keys; to pool by donor, compose the two maps before summing.

## Depends on

None.

## Proof depends on

None.

## Sources

Holmes and Huber, [*Modern Statistics for Modern Biology*, §8.3, Count data](https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-counttable), describes the count table (transposed here). Squair et al., [*Confronting false discoveries in single-cell differential expression*, Methods, “Differential expression analysis methods” (2021)](https://doi.org/10.1038/s41467-021-25960-2), aggregate counts within biological replicates. The definition above makes the grouping key explicit.
