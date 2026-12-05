# Borel’s polynomial transgression theorem

Let F→X→B be a fibration with X contractible and B simply connected. Over a field k,
suppose H^*(F;k) has a simple system of positive-degree transgressive generators x_i
(distinct finite products form a basis), only finitely many in each degree, with x_i
odd-dimensional if char(k)≠2. Then H^*(B;k)=k[y_i], where y_i represents the
transgression of x_i.

## Proof sketch

For each generator form the model spectral sequence with E_2=Λ_k[x_i]⊗k[y_i] and
d_{|y_i|}x_i=y_i. Tensor the models. The map given by x_i and its transgression y_i
commutes with differentials, is an isomorphism on the left column and on E_∞
(contractibility), and hence on the bottom row by the tensor comparison theorem. Its
restriction to that row is multiplicative, giving the polynomial algebra.

## Depends on

- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)

## Proof depends on

- [The tensor-form Serre comparison theorem](serre-tensor-comparison.md)

## Sources

- Allen Hatcher, Spectral Sequences in Algebraic Topology, Chapter 1, reference draft — [checked edition](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), Theorem 1.34 and complete model/comparison proof, pp54–56.
