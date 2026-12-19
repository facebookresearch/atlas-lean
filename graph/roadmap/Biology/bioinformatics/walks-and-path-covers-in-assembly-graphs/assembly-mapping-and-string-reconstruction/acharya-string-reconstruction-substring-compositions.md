# Acharya-Das-Milenkovic-Orlitsky-Pan string reconstruction from substring compositions

A binary string is determined, up to reversal, by the multiset of letter compositions of all its substrings whenever its length is at most 7, or one less than a prime, or one less than twice a prime; for many other lengths confusable strings exist.

For a binary string $s$ of length $n$ let $C(s)$ be the multiset, over all substrings $s_i\cdots s_j$ ($i\le j$), of their compositions (numbers of $0$s and $1$s). Two strings are equivalent if they are equal or reverses of each other; $s$ is reconstructable if every $s'$ with $C(s')=C(s)$ is equivalent to $s$.

**Theorem (Acharya–Das–Milenkovic–Orlitsky–Pan, 2015).** Under the hypotheses above, every binary string of length $n$ is reconstructable from $C(s)$ if $n\le7$, or $n+1$ is a prime, or $n+1$ is twice a prime; and if $n+1$ is a product of two integers each at least $3$, there are non-equivalent strings of length $n$ with equal composition multisets:

$$
n\le7\ \ \text{or}\ \ n+1\in\{p,\,2p:\ p\ \text{prime}\}\ \implies\ \big(C(s)=C(s')\Rightarrow s'\in\{s,\overleftarrow{s}\}\big).
$$

The proof encodes $C(s)$ by a bivariate generating polynomial whose factorizations, of reciprocal type, correspond to interleavings of shorter strings; confusable pairs come from nontrivial factorizations.

## Depends on

None.

## Proof depends on

- [Every principal ideal domain is a unique factorization domain](../../../../RingTheory/factorization-domains/principal-ideal-domain-is-unique-factorization-domain.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Substring composition multisets and their generating bivariate polynomials.
2. Reduction of reconstruction to factorization of reciprocal polynomials.
3. Characterization of reconstructable lengths via primality conditions and constructions of confusable strings.

## Sources

- [J. Acharya, H. Das, O. Milenkovic, A. Orlitsky and S. Pan, *String Reconstruction from Substring Compositions*, SIAM Journal on Discrete Mathematics (2015)](https://doi.org/10.1137/140962486)
