# Blame-subtyping at a GTLC application label

In the cast calculus of the gradually typed λ-calculus (GTLC), a cast between two function types applied to a value is already a value. Write $?$ for the unknown type. On GTLC types take $<:$ to be the least relation containing $b <: b$ for each base type $b$ and $? <: ?$, with two more rules:

- From $A <: G$ infer $A <: ?$ for a ground type $G$ (a base type or $?\to ?$).
- From $C <: A$ and $B <: D$ infer $(A\to B) <: (C\to D)$.

Suppose $\emptyset\vdash e\rightsquigarrow f:T$ by cast insertion. Fix a source label $\ell$. Require $A <: B$ for **every** occurrence of a cast $f' : A\Rightarrow^\ell B$ in $f$. Then $e\Downarrow\mathrm{blame}_{T'}\,\ell$ holds for no type $T'$. An application has a unique source position, but its function cast and its argument cast both carry that position's label.

For the result with explicit wrappers, see [Blame-subtyping for $\lambda^{B\prime}$](blame-subtyping-with-explicit-wrappers.md). For the separate questions of blame polarity and changes of precision, see [Well-typed programs can't be blamed](well-typed-programs-can-t-be-blamed.md) and [The gradual guarantee](the-gradual-guarantee.md).

## Depends on

- [The gradually typed λ-calculus](the-gradually-typed-lambda-calculus.md)
- [The cast calculus and cast insertion](cast-calculus-and-cast-insertion.md)
- [Base types](../../syntax-and-consistency-of-gradual-types/base-ty.md)
- [Gradual λ-terms](../../syntax-and-consistency-of-gradual-types/tm.md)
- [Application labels](../../syntax-and-consistency-of-gradual-types/labels.md)
- [Signature of function constants](../../syntax-and-consistency-of-gradual-types/const-signature.md)

## Proof depends on

None.

## Expansion

- Check that every translation of $e$ has the same casts at $\ell$ as $f$ and contains no explicit blame at $\ell$.
- Show that each GTLC cast-calculus step preserves the absence of explicit blame at $\ell$ together with subtyping at every cast labelled $\ell$, including when a function cast splits or a cast factors through a ground type.
- Use the invariant to exclude a reduction to blame at $\ell$ for any translation witnessing the evaluation of $e$.

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [*Refined Criteria for Gradual Typing*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol032-snapl2015/LIPIcs.SNAPL.2015.274/LIPIcs.SNAPL.2015.274.pdf), SNAPL 2015, LIPIcs 32, §3, pp. 279–281 (source positions, evaluation and cast insertion, values and reduction in Figures 3 and 4), §4.2, p. 283 (subtyping and the single-cast formulation of Theorem 4).
- J. G. Siek and T. Chen, [*Parameterized cast calculi and reusable meta-theory for gradually typed lambda calculi*](https://doi.org/10.1017/S0956796821000241), *Journal of Functional Programming* 31 (2021), e30, §§3.9–3.10 (Figure 9 and the whole-term safety hypothesis of Theorem 16), §5.3.2 (Corollary 58), for the comparison calculus only.
