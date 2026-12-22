# Valid psi-calculus parameters

A parameter choice consists of three nominal datatypes over the same names: terms $\mathbf T$, conditions $\mathbf C$, and assertions $\mathbf A$. They need not be disjoint, and each has substitution by terms from $\mathbf T$. The remaining data are an equivariant channel test $\dot\leftrightarrow:\mathbf T\times\mathbf T\to\mathbf C$, an equivariant composition $\otimes:\mathbf A\times\mathbf A\to\mathbf A$, a unit assertion $\mathbf 1\in\mathbf A$ fixed by every name transposition, and an entailment relation $\vdash\ \subseteq\mathbf A\times\mathbf C$ invariant under simultaneous name transpositions. Write $\Psi\simeq\Phi$ if for every $\varphi\in\mathbf C$, $\Psi\vdash\varphi$ holds exactly when $\Phi\vdash\varphi$ does.

The choice is valid if three requirements hold. First, for each assertion $\Psi$, the relation on terms given by $\Psi\vdash M\mathrel{\dot\leftrightarrow}N$ is symmetric and transitive. Second, for all assertions $\Psi,\Phi,\Theta$, $\Psi\simeq\Phi$ implies $\Psi\otimes\Theta\simeq\Phi\otimes\Theta$. Third, the operation $[\Psi]\otimes[\Phi]=[\Psi\otimes\Phi]$ on assertion equivalence classes is well-defined, associative, and commutative, with $[\mathbf 1]$ as its two-sided identity. Reflexivity of the channel relation on all terms, preservation of entailment under composition with extra assertions, and idempotence of composition are not required.

## Depends on

- [Nominal datatype with substitution](nominal-datatype-with-substitution.md)
- [Transposition of two atoms](../../../programming-language-semantics/nominal-sets/swap.md)
- [Equivariant elements of a nominal set](../../../programming-language-semantics/nominal-sets/is-equivariant.md)

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §2.2, Definitions 2.1–2.3 and the remarks following Definition 2.3, pp. 4–6.
