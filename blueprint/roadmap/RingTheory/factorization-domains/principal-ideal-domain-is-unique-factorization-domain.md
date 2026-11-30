# Every principal ideal domain is a unique factorization domain

Let $R$ be a principal ideal domain. Then $R$ is a unique factorization domain. Every ascending chain of ideals of $R$ is eventually constant, because the union of the chain is principal and its generator lies in one of the ideals; so every nonzero nonunit is a product of irreducible elements. In a principal ideal domain every irreducible element $p$ is prime: if $p \nmid a$, then $1$ is a greatest common divisor of $p$ and $a$, so $1 = rp + sa$ for some $r, s$, and $p \mid ab$ gives $p \mid b = brp + sab$. Primality of the irreducible elements gives uniqueness of the factorizations. The converse fails: $\mathbb{Z}[X]$ is a unique factorization domain but not a principal ideal domain.

## Sources

- Paul Garrett, *Abstract Algebra*, course notes 2023–24, chapter 11 Finitely-generated modules, https://www-users.cse.umn.edu/~garrett/m/algebra/notes_2023-24/11.pdf, Theorem 3.0.1 and Corollary 3.0.2 (section 11.3).
- The Stacks Project Authors, *The Stacks Project*, Section 10.120, Factorization (Tag 034O), Lemma 10.120.13 (Tag 034V), https://stacks.math.columbia.edu/tag/034O.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for every principal ideal domain is a unique factorization monoid: [PrincipalIdealRing.to_uniqueFactorizationMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L369 "PrincipalIdealRing.to_uniqueFactorizationMonoid").
