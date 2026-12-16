# Countable local witnesses for sums of nil right ideals

Work with associative rings with identity. A ring has **(NK)** if it has right ideals $I,J$ such that every element of $I$ is nilpotent, every element of $J$ is nilpotent, but some $a\in I$ and $b\in J$ have $a+b$ not nilpotent. Nilpotence of an element means that some positive power of that element is zero; the exponent need not be uniform across an ideal.

If a ring $R$ has (NK), there exist rings $B\subseteq Q$ with the following properties:

- $B$ is countable, is local, and has (NK).
- $Q$ is simple, right self-injective and von Neumann regular, of type $\mathrm{II}_f$ or type $\mathrm{III}$.

It is $B$ that embeds in $Q$; no embedding of the original $R$ is asserted. The nil right ideals witnessing (NK) belong to $B$. The conclusion does not assert (NK) for $Q$.

## Depends on

- [Ring with identity](../../rings-and-fields/ring-with-identity.md) and [Subring containing the identity](../../rings-and-fields/subring-with-identity.md) give the ambient conventions. Locality here is the noncommutative condition that $B$ has a unique maximal right ideal.
- [Nil left ideal](is-nil-left-ideal.md) and [Köthe's conjecture](conjecture.md) use left ideals; reversing multiplication turns right ideals into left ideals without changing sums or powers of individual elements.
- [Simplicity of a ring and its two-sided ideals](../simple-and-semisimple-rings/simple-ring.md) specifies simplicity of $Q$; its regularity means that for each $u\in Q$ some $v\in Q$ satisfies $uvu=u$.
- Right self-injectivity means that the right module $Q_Q$ is injective; the left-module convention in [Baer's criterion for injective modules](../../modules/baer-criterion.md) applies over the opposite ring.
- In the type classification recalled in §2 (v2, pp. 5–6), $\mathrm{II}_f$ denotes directly finite type $\mathrm{II}$, whereas type $\mathrm{III}$ admits no nonzero idempotent $e$ for which $eQe$ is [Directly Finite](../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/surjunctivity-and-direct-finiteness/directly-finite.md), with $e$ as its identity.

## Proof depends on

- Proposition 1.8 (v2, pp. 3–4) reduces the hypothesis to a prime algebra over a prime field with two generators whose principal right ideals are nil but whose sum as elements is not nilpotent; primality uses the zero ideal as a [Prime two-sided ideal](../jacobson-s-commutativity-theorem/is-prime-ideal.md).
- Lemma 1.12 (v2, p. 5) places that algebra inside a countable prime regular ring in such a way that every nonzero two-sided ideal of the larger ring meets the algebra nontrivially.
- Fact 2.1 (v2, p. 6), the type decomposition recalled from Goodearl, supplies the alternatives for the prime maximal right ring of quotients used in the proof.
- Fact 2.2 (v2, p. 6), also recalled from Goodearl, describes the ideal lattice in the prime right self-injective regular case of type I or II; in the infinite-type cases it guides the choice of an idempotent corner containing a local witness.

## Expansion

Formalize the conditional existence of $B\subseteq Q$, keeping the two right ideals in $B$ separate from the structural conditions on $Q$.

## Sources

- Peter Kálnai and Jan Žemlička, [*Self-injective von Neumann regular rings and Köthe's conjecture*](https://doi.org/10.1016/j.jpaa.2020.106589), *Journal of Pure and Applied Algebra* **225** (2021), no. 5, article 106589. Locators for [arXiv:1912.12159v2](https://arxiv.org/abs/1912.12159v2): ring and (NK) conventions, p. 1; Proposition 1.8, pp. 3–4; Lemma 1.12, p. 5; types and Facts 2.1–2.2, pp. 5–6; Theorem 2.3 and its proof, pp. 6–7.
