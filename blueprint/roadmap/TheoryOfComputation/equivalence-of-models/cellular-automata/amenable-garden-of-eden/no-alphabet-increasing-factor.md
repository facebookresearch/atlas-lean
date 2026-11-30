# A surjective cellular automaton cannot increase alphabet size

Let $G$ be a countable amenable group, let $A,B$ be finite nonempty alphabets, and let $\tau:A^G\to B^G$ be a surjective cellular automaton. Then $|B|\le |A|$.

## Proof sketch

Choose a right Følner sequence $\mathcal F$. Entropy monotonicity and the full-shift formula give

$$
\log|B|=h_{\mathcal F}(B^G)
=h_{\mathcal F}(\tau(A^G))
\le h_{\mathcal F}(A^G)=\log|A|.
$$

Since both cardinalities are positive, strict monotonicity of the logarithm yields the claim. This compares whole full shifts, not arbitrary invariant subsets of them.

## Depends on

- [Amenable groups](../../../../GroupTheory/geometric-group-theory/amenable-groups/is-amenable.md)
- [Cellular automata on groups](../group-foundations/cellular-automata-on-groups.md)

## Proof depends on

- [The countable Følner criterion](countable-folner-criterion.md)
- [Entropy of the full shift](entropy-of-full-shift.md)
- [Entropy does not increase](entropy-does-not-increase.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Corollary 5.12 and its proof, expressed in contrapositive form.
