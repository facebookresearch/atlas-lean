# The discriminant of a polynomial with any nonzero leading coefficient

Let $K$ be a field and $f\in K[X]$ a polynomial of degree $m\ge1$ with leading coefficient $c\ne0$ and formal derivative $f'$. Write $\operatorname{disc}_X(f)$ for Mathlib’s `Polynomial.discr` applied to $f$. The identity `Polynomial.resultant_deriv` gives

$$\operatorname{disc}_X(f)=(-1)^{m(m-1)/2}\,c^{-1}\operatorname{Res}_{m,m-1}(f,f'),$$

where $\operatorname{Res}_{m,m-1}$ is the Sylvester resultant with sizes $m$ and $m-1$. The sizes are fixed by the degree of $f$, even when $f'$ has smaller degree. The polynomial $f$ need not be monic. If $f$ splits over $\overline K$ with roots $x_1,\ldots,x_m$, repeated according to multiplicity, this is the convention $\operatorname{disc}_X(f)=c^{2m-2}\prod_{i<j}(x_i-x_j)^2$.

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §3, (3.1)–(3.2), p. 865, for the resultant and discriminant conventions.
