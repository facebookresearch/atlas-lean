# Oil-and-vinegar polynomials in coordinates

Let $F$ be a field, and write $x_i$ for the
vinegar variable `X (Sum.inl i)`, $i < v$, and $x_{v+j}$ for the oil variable `X (Sum.inr j)`,
$j < o$. A polynomial $f$ over $F$ is an oil-and-vinegar polynomial, homogeneous of degree $2$
with no oil–oil monomial, if and only if there are $\alpha \in F^{v \times v}$ and
$\beta \in F^{v \times o}$ with

$$f = \sum_{i, j < v} \alpha_{ij} x_i x_j + \sum_{i < v,\, j < o} \beta_{ij} x_i x_{v+j}.$$

## Sources

- W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0, 2026, Section 2.3, p. 10, which writes each OV-polynomial over $\mathbb{F}_q$ as $\sum_{i=1}^{v} \sum_{j=i}^{n} \alpha_{ij} x_i x_j$ and notes that the oil variables never mix with oil variables.
