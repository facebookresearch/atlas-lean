# A bent truth table on at least four bits has binary degree at most half its arity

Let $m\ge2$ and suppose the sign encoding of a Boolean function on $2m$ bits has Fourier
coefficients all of magnitude $2^{-m}$. Mark a subset of input positions by giving those
positions negative signs. In the binary multilinear polynomial expressing the output bit
on these marked-subset inputs, every coefficient on more than $m$ positions is zero.
The bit is one for the positive output sign and zero for the negative sign.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Definition 6.26, p. 151, defines bentness and Proposition 6.21, p. 149, gives binary interpolation. Exercise 6.13, p. 165, asks for the half-arity binary degree bound for bent functions on more than two bits. The bound is proved here.
