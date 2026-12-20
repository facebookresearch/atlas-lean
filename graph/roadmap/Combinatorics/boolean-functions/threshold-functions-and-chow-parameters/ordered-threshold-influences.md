# Threshold weights order feature pivotality under uniform inputs

For a threshold gate with real offset and real weights on $n$ independent fair signs,
output true when the affine score is nonnegative and false otherwise. If one weight has
magnitude at least that of another, flipping its bit changes the prediction at least as
often. In particular, sorting inputs by decreasing absolute weight sorts their uniform
pivotal probabilities in the same weak order. Zero weights and threshold ties are allowed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 5.3, p. 134, asks for monotone ordering of coordinate influences when the threshold weights are sorted by magnitude. With the sign convention of §5.1, p. 113, the pairwise pivotality comparison is proved here.
