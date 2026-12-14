# Critical coverage and extinction under uniform vaccination

Let $d\ge1$ be an integer and consider the random-mixing multitype branching approximation with types $1,\ldots,d$. Let $M=(m_{ij})$ be its finite mean offspring matrix, where $m_{ij}$ is the expected number of type-$j$ children of a type-$i$ individual. Assume $M$ is nonnegative and primitive, and put $R_0=\rho(M)>1$, where $\rho(M)$ is the spectral radius.

Assume all types have the same vaccine response and individuals are vaccinated with a perfect vaccine uniformly at random without replacement. For a coverage $p\in[0,1]$, the fraction of infectious contacts blocked is $p$, and the vaccinated mean matrix is $M_p=(1-p)M$. For $p<1$, assume the vaccinated branching process is nonsingular: it is not the case that every type produces exactly one child almost surely.

Start the vaccinated branching process with one individual of any fixed type $j\in\{1,\ldots,d\}$. Let $X_n$ be its total number of individuals in generation $n$, with $X_0=1$. Extinction means that $X_n=0$ for some finite generation $n$.

The critical coverage is

$$
p_c=1-\frac{1}{R_0}.
$$

It lies in $(0,1)$. The vaccinated mean reproduction number $(1-p)R_0$ equals one exactly at $p=p_c$. For every $p\in[p_c,1]$, the vaccinated branching process becomes extinct almost surely.

## Depends on

- [Generation laws of a multitype Galton–Watson process](../../../../../Probability/branching-processes/galton-watson-process/law-2.md)
- [Extinction probabilities of a multitype Galton–Watson process](../../../../../Probability/branching-processes/galton-watson-process/extinction-prob-2.md)
- [Mean reproductive matrix of infectious units and R0 in structured populations](../../../deterministic-transmission-models/global-stability-of-sx1-xn-epidemic-models/compartmental-transmission-models/reproduction-number-of-infectious-units/mean-reproductive-matrix-of-infectious-units.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Uniform vaccination scales the mean offspring matrix](uniform-vaccination-scales-the-mean-offspring-matrix.md)

## Proof depends on

- [Generation laws of a multitype Galton–Watson process](../../../../../Probability/branching-processes/galton-watson-process/law-2.md)
- [Extinction probabilities of a multitype Galton–Watson process](../../../../../Probability/branching-processes/galton-watson-process/extinction-prob-2.md)
- [Uniform vaccination scales the mean offspring matrix](uniform-vaccination-scales-the-mean-offspring-matrix.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- The extinction criterion for a positively regular, nonsingular multitype branching process cited through reference [28] by Pellis, Ball and Trapman (2012), Section 2.2: survival has positive probability if and only if the Perron root exceeds one.
- Pellis, Ball and Trapman (2012), Section 2.1, "Random mixing single-type populations", vaccination paragraph, and Section 2.2, uniform-vaccination paragraph.

## Expansion

Identify reference [28] in Pellis, Ball and Trapman (2012) and its exact multitype extinction theorem. Supply a graph page with the theorem's complete hypotheses, nonsingularity convention, initial condition, critical case and proof prerequisites, then link it in both dependency sections. Verify that the criterion applies to the vaccinated process for $p<1$ and handle the zero-offspring endpoint $p=1$ separately. Resolve the matrix-scaling page's proof dependencies.

## Sources

- L. Pellis, F. Ball and P. Trapman, *Reproduction numbers for epidemic models with households and other social structures. I. Definition and calculation of $R_0$*, Mathematical Biosciences 235 (2012), 85–97. <https://doi.org/10.1016/j.mbs.2011.10.009> Section 2.1, "Random mixing single-type populations", nonsingularity and vaccination paragraphs; Section 2.2, "Random mixing multi-type populations", survival criterion and final vaccination paragraph.
