# Base change of a representation

Let `K → L` be a field extension, `G` a group and
`ρ` a representation of `G` on a finite-dimensional `K`-vector space `W`. Then
`ρ.baseChange L`, acting on `L ⊗[K] W` by `id ⊗ ρ g`, is a representation of `G` over `L` of
dimension `dim_K W`, and its character is the image of that of `ρ`:
`trace (id ⊗ ρ g) = algebraMap K L (trace (ρ g))` for every `g`.

Proof. A $K$-basis of $W$ gives an $L$-basis of $L \otimes_K W$ of the same size, in which $\mathrm{id}_L \otimes \rho(g)$ has
the image in $L$ of the matrix of $\rho(g)$.
