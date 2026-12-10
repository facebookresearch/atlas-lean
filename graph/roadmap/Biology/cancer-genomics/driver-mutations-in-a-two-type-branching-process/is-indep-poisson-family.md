# Independent Poisson point sets

`IsIndepPoissonFamily P S ν` says that under `P` the
random sets `S i ω ⊆ E` (`i : ι`) are independent Poisson point sets with intensities `ν i`:
for every `n`, indices `i j` and measurable sets `A j` (`j : Fin n`) with `ν (i j) (A j) < ∞`
such that `A j` and `A j'` are disjoint whenever `j ≠ j'` and `i j = i j'`, the law under `P` of
the vector of counts `#(S (i j) ω ∩ A j)`, read in `[0, ∞]`, is the product over `j` of the
Poisson laws of means `ν (i j) (A j)`.

## Sources

- G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017), Definition 3.1, applied to the independent processes `Π_k` of J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*, arXiv:2001.01175 (2020), Section 4.
