# Composition of signed mask-correlation matrices

The signed correlation matrix of a composite binary map is a matrix product.

Let $n,m,\ell\in\mathbb{N}$, $V_j=\mathbb F_2^j$ (with $V_0$ a singleton and empty parity $0$), $S:V_n\to V_m$, and $T:V_m\to V_\ell$ be any fixed maps. For every $u\in V_n$ and $w\in V_\ell$,

$$
C_{T\circ S}(u,w)=\sum_{v\in V_m}C_S(u,v)C_T(v,w).
$$

Matrices index input masks first and output masks second. The coefficients are rational, signed and normalized by the size of each map's _own domain_: $2^n$ for $S$ and $T\circ S$, $2^m$ for $T$. The sum includes the zero mask. It needs neither independence nor bijectivity.

## Sources

- [Joan Daemen, René Govaerts and Joos Vandewalle, “Correlation Matrices”](https://doi.org/10.1007/3-540-60590-8_21), equations (15)–(16), transposed to input-mask-first indexing.
- [Joan Daemen, *Cipher and Hash Function Design*](https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf), §5.4.2 (correlation matrix of a composite mapping).

The theorem proved here holds for all natural widths $n, m, \ell \in \mathbb{N}$, including zero widths.
