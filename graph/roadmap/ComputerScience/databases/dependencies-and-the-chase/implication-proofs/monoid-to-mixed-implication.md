# Reduction from monoid word consequences to mixed implication

Given a finite alphabet $\Gamma$, a finite set $E$ of equations between words in $\Gamma^*$ and a further equation $e$, one can effectively construct a finite database schema $S$, a finite set $F$ of FDs and INDs on $S$, and an IND $\sigma$ on $S$. The construction has both properties:

- $E$ implies $e$ under all homomorphisms into arbitrary monoids if and only if $F\models_{\rm unr}\sigma$.
- $E$ implies $e$ under all homomorphisms into finite monoids if and only if $F\models_{\rm fin}\sigma$.

Database values range over a fixed countably infinite set. The schema is not fixed: the construction uses attributes indexed by prefixes of words in the input. An IND conclusion already suffices for a reduction to the decision problems allowing either kind of conclusion.

## Depends on

- [Functional and inclusion dependencies on a schema](../dependency.md)
- [Finite implication of dependencies](../finitely-implies.md)
- [Unrestricted implication of dependencies](../implies.md)

## Expansion

The proof has three parts to establish separately. Encode a monoid countermodel using rows for pairs of word images and their products; only the image of the free monoid is needed, so its elements can be coded in the countable value domain. Conversely, extract a monoid on the generated word images from a database counterexample, using the FDs to make multiplication well defined. These translations preserve finite counterexamples: finitely many word images give finitely many rows, and a finite database has finite active domain. Finally replace the construction's auxiliary inclusion with a repeated left-hand attribute by proper distinct-position INDs on an extended schema, preserving both implications (Exercise 9.4(e)). The auxiliary inclusion itself is not an IND in the stated syntax.

- Take for $S$, $F$ and $\sigma$ the schema, the dependencies and the target of the [encoding](monoid-word-dependency-encoding.md) of $(\Gamma,E,e)$, which are computed directly from $\Gamma$, $E$ and $e$ (used without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), pp. 200–201).
- Note that the encoding's inclusion 8 repeats the attribute $A_y$ on its left side, so it is not an inclusion dependency in the stated syntax (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 200).
- If some monoid $M$ and homomorphism $h:\Gamma^*\to M$ satisfy the equations of $E$ but not $e$, move the [instance of $h$](monoid-homomorphism-instance.md), which satisfies the encoding dependencies and violates $\sigma$, into the fixed value domain: its values lie in the countable set $h(\Gamma^*)$, and an injective renaming of values preserves the satisfaction and the violation of functional and inclusion dependencies, so $F$ does not imply $\sigma$ (not covered in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 201, which uses the instance with its values in $M$).
- If $E$ implies $e$ under all homomorphisms into arbitrary monoids, prove that every nonempty instance satisfying the encoding dependencies satisfies $\sigma$: the [monoid it yields](encoding-instance-monoid.md) satisfies $E$, since the inclusions 9 and its columns $I[A_{\alpha_i}]=\{h(\alpha_i)\}$ and $I[A_{\beta_i}]=\{h(\beta_i)\}$ give $h(\alpha_i)=h(\beta_i)$, hence $h(\alpha)=h(\beta)$, and the columns $A_\alpha$ and $A_\beta$ both equal $\{h(\alpha)\}$ (Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).
- Note that the empty instance satisfies $\sigma$, so it is no counterexample (not covered in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 202).
- Replace the encoding's inclusion 8 by inclusion dependencies with distinct attributes on an extended schema, preserving both unrestricted and finite implication (stated without proof in Abiteboul, Hull and Vianu, 1995, proof of Theorem 9.2.4(a), p. 200, for the whole set of dependencies, functional dependencies included, with a pointer to Exercise 9.4(e), p. 212, which poses the construction only for sets of left-repeats inclusion dependencies).

## Proof depends on

- [Satisfaction of a schema dependency](../holds-in-2.md)
- [A joint witness for a projected row](../holds-in-iff-exists-row.md)
- [Finite extents and finite active domain](../is-finite-iff-finite-active-domain.md)
- [Dependencies encoding monoid word equations](monoid-word-dependency-encoding.md)
- [The instance of a monoid homomorphism satisfies the encoding](monoid-homomorphism-instance.md)
- [A database satisfying the encoding yields a monoid](encoding-instance-monoid.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, Theorem 9.2.4(a), construction and proof, pp. 199–202, and Exercise 9.4(e). The chapter's bibliographic notes credit the reduction to A. K. Chandra and M. Y. Vardi (1985).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, the authors' online version of the book, PDF of 17 February 2010 (SHA-256 5d633e4514799a123616c565beeaa498d9900f615969273b320a969fb0c336a0), read; published by Addison-Wesley, 1995.
