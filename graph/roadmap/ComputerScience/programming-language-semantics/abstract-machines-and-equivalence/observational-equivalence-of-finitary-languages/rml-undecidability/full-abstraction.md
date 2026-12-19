# Complete plays characterize RML observational equivalence

Let $\Gamma\vdash M:\theta$ and $\Gamma\vdash N:\theta$ be two finitary RML terms in the same typing context and of the same type. Write $\sigma_M$ and $\sigma_N$ for their strategies on the prearena interpreting this type sequent in the call-by-value game model. Then

$$
 \Gamma\vdash M\cong N:\theta
 \quad\Longleftrightarrow\quad
 \operatorname{comp}(\sigma_M)=\operatorname{comp}(\sigma_N).
$$

The left side compares termination in all closing contexts of result type $\mathsf{unit}$. The right side compares sets of complete justified plays, not just the underlying sequences of move labels.

## Depends on

- [Observational equivalence in finitary RML](observational-equivalence.md)
- [Complete plays of a call-by-value strategy](complete-plays.md)

## Proof depends on

- [Observational approximation by inclusion of nonempty complete plays](complete-play-inclusion.md)

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, Section 2, “Game Semantics”, pp. 252–254, Theorem 1 (Abramsky and McCusker).
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 3.4, full abstraction for observational approximation and equivalence.
