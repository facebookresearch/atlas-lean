# Interactive proofs with perfect soundness are in NP

Let $L$ have an interactive proof whose verifier runs in probabilistic polynomial time, which some prover makes accept every $x \in L$ with probability one (perfect completeness), and which accepts no $x \notin L$ with positive probability against any prover (perfect soundness). Then $L \in \mathrm{NP}$.

## Proof sketch

For $x \in L$ some transcript of polynomially many messages together with the verifier's coin sequence leads to acceptance; it is a polynomial-length certificate that can be checked by rerunning the verifier on those coins and messages. For $x \notin L$ no such accepting transcript exists, by perfect soundness.

## Expansion

Statement prerequisites:

- [The complexity class NP](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008, Section 9.1.2, Proposition 9.2.
