# BC± defines exactly the polynomial-time functions

Linearity of safe arguments costs no expressive power once two restricted constructs on safe arguments are added. The algebra $\mathrm{BC}^\pm$ still defines exactly the polynomial-time functions, and its soundness comes from an interpretation in light affine logic.

**Theorem (Murawski and Ong).** A unary function $f : \mathbb N \to \mathbb N$ is computable by a Turing machine running in time polynomial in the length of the binary representation of its input if and only if it is definable in [$\mathrm{BC}^\pm$](linear-safe-recursion-algebras.md) as a function $f(x :)$ with one normal argument and no safe arguments.

The completeness half needs a new encoding: Bellantoni and Cook's proof, and Handley's, duplicate safe arguments, which $\mathrm{BC}^\pm$ forbids. Since the proof of soundness interprets $\mathrm{BC}^\pm$ in light affine logic, completeness of $\mathrm{BC}^\pm$ yields a new proof that every polynomial-time function is representable in light affine logic.

**Shape of the argument.** *Soundness.* Every $\mathrm{BC}^-$ function has a compositional interpretation as a light affine logic term, in which the normal variables have type $\mathrm{BINT}$ and the safe variables type $\S^k \mathrm{BINT}$. The case construct and recursion on a safe argument are interpretable too, and light affine logic terms of fixed type normalize in polynomial time. *Completeness.* A polynomial clock $f_p(n :)$, a string of $p(|n|)$ ones, is defined for each polynomial $p$. Configurations of a Turing machine are encoded as numbers, and one step is coded with the case and permutation constructs. A machine $g$ running in time $p(|n|)$ is then simulated by $\operatorname{extract}(\operatorname{iterate}(f_p(n :) : \operatorname{init}(n :)) :)$.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)

## Proof depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Polynomial-time computable functions](../is-poly-time.md)

## Expansion

- Missing proof subresult (cited, not proved, in the source): polynomial-time normalization of light affine logic (source Theorem 5(i), attributed to Girard's light linear logic, Inform. and Comput. 143 (1998), and Asperti's light affine logic) — needed for the soundness direction.
- Missing proof subresult (proved in the source): the compositional interpretation of BC⁻ in light affine logic (Theorem 10) and of the case and safe-recursion constructs (Section 5.1), with the source's notion of safe and normal variables in light affine logic (Section 2, Definition 6).
- Missing proof subresult (proved in the source): encoding of polynomial clocks and Turing-machine configurations in BC± (Sections 5.3–5.8).

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoret. Comput. Sci. 318 (2004) 197–223, publisher's version deposited in the Oxford University Research Archive](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), [doi:10.1016/j.tcs.2003.10.017](https://doi.org/10.1016/j.tcs.2003.10.017): Theorem 13 (p. 211); Section 5.1 on interpreting the case construct and recursion on safe arguments in light affine logic (pp. 211–215); Section 5.2 to 5.8, completeness, including the remark on Bellantoni–Cook's and Handley's proofs and the closing note on light affine logic (pp. 215–218); Theorem 10 (p. 205) and Theorem 5, attributed to Girard (p. 203).
