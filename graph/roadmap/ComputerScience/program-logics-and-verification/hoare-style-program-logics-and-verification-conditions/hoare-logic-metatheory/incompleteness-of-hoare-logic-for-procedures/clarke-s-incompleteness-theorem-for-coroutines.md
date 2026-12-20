# Clarke's incompleteness theorem for coroutines

No Hoare axiom system is both sound and complete in the sense of Cook for
[Clarke's coroutine language](clarke-s-coroutine-language.md) $L_{c,r}$. In this language,
each of the two routines of a coroutine may declare its own parameterless recursive procedure.

## Depends on

- [Algol-like programs with procedure parameters](algol-like-programs-with-procedure-parameters.md) (Cook's criterion for soundness and completeness)
- [Clarke's coroutine language](clarke-s-coroutine-language.md)

## Proof depends on

- [Halting is undecidable for coroutines with recursive procedures](halting-is-undecidable-for-coroutines-with-recursive-procedures.md)
- [Assertion languages over finite interpretations are expressive](assertion-languages-over-finite-interpretations-are-expressive.md) (the finite-domain argument)

## Informally uses

- [Clarke's incompleteness theorem](clarke-s-incompleteness-theorem.md) (the proof pattern for procedure parameters)

## Sources

- E. M. Clarke Jr., [Programming Language Constructs for Which It Is Impossible To Obtain Good Hoare Axiom Systems](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf), *Journal of the ACM* 26(1):129–147, 1979, §8, Lemma 8.1 and Theorem 8.1, pp. 144–146; §3, proof of Theorem 3.1, pp. 135–136, using §2, Lemma 2.1 and Definition 2.3, p. 133.
