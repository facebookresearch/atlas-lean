# Nondeterministic polynomial time beyond deterministic recognition with equality atoms

For equality atoms there is an orbit-finite input alphabet and a language decidable in nondeterministic polynomial time that no deterministic Turing machine with atoms even semidecides. The quantifier over alphabets matters: this is not a separation for ordinary binary strings.

A triangle is an unordered set of three ordered pairs on six distinct atoms. A letter records a triangle only up to reversing an even number of its three pairs. A word belongs to the language if one can choose a representative for every letter so that whenever an unordered pair occurs more than once, it is always oriented the same way. The empty word satisfies this condition. Nondeterminism guesses representatives and checks pairs for conflicts. A deterministic machine cannot simply enumerate the representatives of each class: no finitely supported function selects one representative triangle from every class.

The nonexistence of a deterministic recognizer is stronger than the nonexistence of a deterministic polynomial-time decider: even allowing divergence on nonmembers does not suffice. It concerns these atom machines on this structured alphabet, not the classical P versus NP problem.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Proof depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Expansion

Separate the consistency test for guessed representatives, the orbit-finite algebra simulating a deterministic recognizer, and the nonrecognizability of the triangle language by such algebras. The symmetry argument alone is not the lower-bound proof.

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, Theorem III.1 and §§III-A–III-C; Theorems III.2 and III.3.
