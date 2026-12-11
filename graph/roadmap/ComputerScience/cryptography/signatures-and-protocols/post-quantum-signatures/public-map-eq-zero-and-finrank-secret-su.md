# The UOV public map vanishes on its secret subspace

Let $F$ be a field,
$f_1, \dots, f_o$ oil-and-vinegar polynomials over $F$ in the variables $x = (x_V, x_O)$, and $T$
an invertible matrix over $F$ with rows and columns indexed by `Fin v ⊕ Fin o`. Then the public map
$\mathcal{P} = \mathcal{F} \circ T$ vanishes on the secret subspace
$\mathcal{O} = T^{-1}(\{x_V = 0\})$, and $\mathcal{O}$ has dimension $o$.

## Sources

- derived here. W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 11, calls $\mathrm{span}(T^{-1}(e_{v+1}), \dots, T^{-1}(e_n))$ the oil space, and p. 12 describes the public polynomials of UOV 3.0 as polynomials that vanish on it.
