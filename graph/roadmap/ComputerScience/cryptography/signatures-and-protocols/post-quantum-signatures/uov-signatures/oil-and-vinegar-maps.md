# Oil-and-vinegar quadratic maps and the UOV trapdoor

Let $F$ be a finite field with decidable equality, let $v,o$ be nonnegative integers and put $n=v+o$. Write $x=(x_V,x_O)\in F^n$ with $v$ vinegar coordinates and $o$ oil coordinates. An oil-and-vinegar polynomial is homogeneous of degree two with no oil–oil monomial: every term with nonzero coefficient contains a vinegar variable. This includes the zero polynomial.

For the original UOV construction, key generation draws $f_1,\ldots,f_o$ independently and uniformly from these polynomials over $F$. Independently, it draws a matrix $T$ uniformly from the invertible $n\times n$ matrices over $F$. The central map is $\mathcal{F}(x)=(f_1(x),\ldots,f_o(x))$. The output is the public map $\mathcal{P}:F^n\to F^o$, $\mathcal{P}(x)=\mathcal{F}(Tx)$, paired with the secret key $((f_1,\ldots,f_o),T)$.

This definition allows empty coordinate blocks: for $v=0$ the only choice for each polynomial is zero, and for $o=0$ the tuple of polynomials is empty.

## Remarks

Other pages state these related results.

- [Oil-and-vinegar polynomials in coordinates](../is-oil-vinegar-iff.md)
- [Oil-and-vinegar polynomials vanish on the oil subspace](../eval-eq-zero-of-mem-oil-subspace.md)
- [The UOV public map vanishes on its secret subspace](../public-map-eq-zero-and-finrank-secret-su.md)
- [The UOV 3.0 oil space is a secret subspace](../oil-space-eq-secret-subspace-and-finrank.md)
- [The UOV 3.0 matrix $P^{(3)}$](../eq-zero-on-oil-space-iff-eq-upper.md)
- [Uniqueness of the UOV 3.0 matrix $P^{(3)}$](../exists-unique-block-triangular-eq-zero-o.md)
- [The fields of UOV 3.0](../irreducible-and-nat-card-f16-f256.md)

## Sources

- W. Beullens et al., [*UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV_Specification_R3.pdf), version 3.0, 30 August 2026. Section 2.1, p. 7 and Section 2.3, pp. 9–10 (Figure 1) give the finite field, polynomials and original key generation for $m=o$ and $n>2m$. The definition here allows arbitrary $v,o$. For the related pages, see Section 3.1, pp. 11–12 for the original secret subspace and the version 3.0 column space, upper-triangular public matrices and $\mathrm{Upper}$ operation, and Section 3.3, p. 19 for the two fields.
