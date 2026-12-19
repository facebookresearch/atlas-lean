# Uniform vaccination scales the mean offspring matrix

Let $d\ge1$ be an integer. Consider the multitype branching process approximating the early epidemic in a random-mixing population with types $1,\ldots,d$. For $i,j\in\{1,\ldots,d\}$, let $m_{ij}$ be the finite expected number of type-$j$ children of a type-$i$ individual, and let $M=(m_{ij})$. Assume $M$ is primitive: its entries are nonnegative and some power $M^k$, with integer $k\ge1$, has every entry strictly positive. Write $\rho(M)$ for its spectral radius.

Assume all types have the same vaccine response. Let $p\in[0,1]$ be the fraction of infectious contacts blocked by vaccination. For a perfect vaccine, individuals are selected uniformly at random without replacement. The mean offspring matrix after vaccination is

$$
M_p=(1-p)M.
$$

For $0\le p<1$, $M_p$ is primitive and its Perron root is $(1-p)\rho(M)$. At $p=1$, $M_p$ is the zero matrix and is not primitive.

## Depends on

- [Mean reproductive matrix of infectious units and R0 in structured populations](../../../deterministic-transmission-models/global-stability-of-sx1-xn-epidemic-models/compartmental-transmission-models/reproduction-number-of-infectious-units/mean-reproductive-matrix-of-infectious-units.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Proof depends on

- Pellis, Ball and Trapman (2012), Section 2.2, "Random mixing multi-type populations": the uniform-vaccination reduction of the mean matrix.
- The matrix-power and eigenvalue scaling steps for multiplication by a positive scalar.
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Expansion

Provide graph pages for the positive-scalar matrix-power and eigenvalue scaling steps needed to obtain primitivity and the Perron root of $M_p$ from the mean-matrix identity. Keep the endpoint $p=1$ separate from the primitive case.

## Sources

- L. Pellis, F. Ball and P. Trapman, *Reproduction numbers for epidemic models with households and other social structures. I. Definition and calculation of $R_0$*, Mathematical Biosciences 235 (2012), 85–97. <https://doi.org/10.1016/j.mbs.2011.10.009> Section 2.2, "Random mixing multi-type populations", final paragraph on equal vaccine response and uniform vaccination.
