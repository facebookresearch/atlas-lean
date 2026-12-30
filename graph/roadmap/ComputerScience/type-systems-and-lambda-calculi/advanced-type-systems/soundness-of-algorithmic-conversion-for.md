# Soundness of algorithmic conversion for dependent type theory

For Martin-Löf type theory with dependent function types with $\eta$, natural numbers and one universe à la Russell, with declarative typing and judgmental equality, the type-directed algorithmic conversion checker is sound: if it accepts $\Gamma \vdash A \sim B$ for well-formed types, then $\Gamma \vdash A = B$ holds, and likewise for terms at a type.

## Depends on

- [Pure type systems and the calculus of constructions](pure-type-systems-and-the-calculus-of.md)
- [The type theory λΠUN](martin-lof-type-theory-with-one-universe/the-type-theory-lambda-pi-u-n.md)
- [Algorithmic conversion for λΠUN](martin-lof-type-theory-with-one-universe/algorithmic-conversion-for-lambda-pi-u-n.md)

## Proof depends on

- [Π-injectivity and syntactic validity for λΠUN](martin-lof-type-theory-with-one-universe/pi-injectivity-and-syntactic-validity-for-lambda-pi-u-n.md)
- [Neutral type equality for λΠUN](martin-lof-type-theory-with-one-universe/neutral-type-equality.md)
- [Universe membership for λΠUN](martin-lof-type-theory-with-one-universe/universe-membership-for-lambda-pi-u-n.md)
- [Typed weak head reduction in λΠUN](martin-lof-type-theory-with-one-universe/typed-weak-head-reduction-in-lambda-pi-u-n.md), for reduction being contained in conversion

## Expansion

This page becomes ready once:

- Universe membership in the form needed for the comparison of two elements of $\mathsf{U}$: no element of $\mathsf{U}$ has $\mathsf{U}$ as a type component (that is, it is not $\mathsf{U}$, and when it is a Π-type neither part has $\mathsf{U}$ as a type component), and if $\Gamma \vdash A : \mathsf{U}$ and $\Gamma \vdash A = B$ then $\Gamma \vdash A = B : \mathsf{U}$. This extends Theorem 3.34 of the source, which assumes that $\mathsf{U}$ does not occur at all (proof prerequisite; not yet stated)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, "Decidability of conversion for type theory in type theory", *Proceedings of the ACM on Programming Languages* 2(POPL), Article 23, 2018, <https://doi.org/10.1145/3158111>: Section 4.2, Lemma 4.3 (soundness). In the [author-hosted final version](https://www.cse.chalmers.se/~abela/popl18.pdf), Lemma 4.3 and its proof are on p. 23:23; the proof is by induction on the algorithmic judgements, using syntactic validity (Theorem 3.26), universe membership (Theorem 3.34), neutral type equality (Theorem 3.33) and reduction being contained in conversion (Lemma 2.2).
