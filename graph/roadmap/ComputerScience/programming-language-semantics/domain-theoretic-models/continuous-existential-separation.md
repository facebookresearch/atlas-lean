# The continuous existential separates computability from definability in parallel PCF

Let $\mathcal{L}_{PA}$ be Plotkin's PCF with the parallel conditional at both ground
types and no existential constant. Use its standard model, with flat ground domains
and all continuous functions at arrow types. Set $\sigma=(\iota\to o)\to o$, where
$\iota$ is the type of natural numbers and $o$ the type of truth values.

The denotations of closed $\mathcal{L}_{PA}$ terms of type $\sigma$ form a proper
subset of the computable elements of $D_\sigma$. The continuous existential $\exists$
witnesses the strict inclusion:

- For Plotkin's enumeration $(e_n^\sigma)_{n\ge 0}$ of the finite elements of $D_\sigma$,
  the set $\{n\ge 0 : e_n^\sigma\sqsubseteq\exists\}$ is recursively enumerable, where
  $\sqsubseteq$ is the domain order.
- For every closed $\mathcal{L}_{PA}$ term $M$ of type $\sigma$, its denotation
  $\mathcal{A}_{PA}[\![M]\!]$ differs from $\exists$.

## Depends on

- [PCF with the parallel conditional](pcf-with-the-parallel-conditional.md)
- [Computable elements of the PCF model](computable-elements-of-the-pcf-model.md)
- [The continuous existential in the PCF model](continuous-existential.md)

## Proof depends on

- [Finite elements are definable in PCF with the parallel conditional](finite-elements-are-definable-with-parallel.md)
- [The sequential conditional is definable](denote-cond-of-pcond.md)

## Expansion

Both proof obligations concern $\mathcal{L}_{PA}$ without an existential constant.

- Establish the finite-reduction bound of Section 5, pages 250–251. Let $F$ and $T_n$
  be closed terms of type $\iota\to o$ denoting, respectively, the constantly false
  predicate and the predicate that returns $\mathit{tt}$ at $n$ and $\bot$ elsewhere
  ($n=0,1,\ldots$). Let $E$ have ground type and sole free variable $\alpha:\iota\to o$.
  If $E[F/\alpha]$ and $E[T_n/\alpha]$ have distinct non-bottom denotations for infinitely
  many $n$, then for every integer $k\ge 0$, $E[F/\alpha]$ cannot reach a constant
  in $k$ or fewer reduction steps.
- Link computational adequacy for $\mathcal{L}_{PA}$ as a proof prerequisite. At either
  ground type, if a closed term has the same denotation as a constant $c$ of that type,
  it reduces to $c$ in zero or more steps.

## Background

- [Parallel or is not definable in PCF](parallel-or-is-not-definable-in-pcf.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 2, pages 225–230 (types, closed terms and standard interpretation); Section 5, pages 248–249 (coding, computability and the inclusion), page 250 (the computable counterexample) and pages 250–251 (non-definability).
- In the same article, Section 4, pages 236–237 (the parallel language, simulation of the sequential conditional and the parallel analogue of Theorem 3.1 on page 230) and pages 238–240 (step functions and Lemma 4.5) supply the prerequisites for the argument on page 250.
