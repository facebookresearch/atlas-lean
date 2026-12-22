# EdDSA point encoding

Fix EdDSA parameters and write $e$ for the $(b-1)$-bit field encoding. For $x\in\mathbb F_p$ let $\sigma(x)$ be $1$ if $e(x)$ follows $e(-x)$ in lexicographic order and $0$ otherwise. The comparison starts with the first bit of each string, with $0<1$.

The encoding of a point $(x,y)$ in the curve group $E$ is the $b$-bit string

$$
\mathrm{ENC}(x,y)=e(y)\mathbin\Vert\sigma(x),
$$

where $\Vert$ denotes concatenation.

## Depends on

- [EdDSA parameters](eddsa-parameters.md)

## Proof depends on

None.

## Sources

- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 2 and 3.1.
