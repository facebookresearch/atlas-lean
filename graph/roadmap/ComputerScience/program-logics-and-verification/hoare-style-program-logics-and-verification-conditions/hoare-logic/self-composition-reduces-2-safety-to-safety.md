# Self-composition reduces 2-safety to safety

Two forms of self-composition turn a property of pairs of executions into a property of single executions.

1. **Systems and $k$-products.** A system is a nonempty set of infinite traces over states $\Sigma$. The *$k$-product* $S^k$ of a system $S$ is the system over $\Sigma^k$ whose traces combine $k$ traces of $S$ position by position. For fixed $\Sigma$ and $k$, every $k$-safety hyperproperty $K$ over $\Sigma$ admits a safety property $\hat K$ over $\Sigma^k$ such that, for every system $S$ over $\Sigma$, $S\in K$ if and only if $S^k\subseteq\hat K$. The case $k = 2$ is the parallel self-composition $S \times S$.
2. **Programs, terminating runs.** For an IMP command $c$ and relations $\mathit{Pre}$ on pairs of initial states and $\mathit{Post}$ on pairs of final states, the following are equivalent:
    - for all $s_0, s_1$ with $\mathit{Pre}(s_0, s_1)$ and all terminating runs $\langle c, s_0\rangle \Downarrow t_0$ and $\langle c, s_1 \rangle \Downarrow t_1$, we have $\mathit{Post}(t_0, t_1)$;
    - the partial-correctness Hoare triple $\{\langle s_0, s_1 \rangle \mid \mathit{Pre}(s_0, s_1)\}\ c^{(0)} ; c^{(1)}\ \{\langle t_0, t_1 \rangle \mid \mathit{Post}(t_0, t_1)\}$ is valid, read on the sequential self-composition through the state pairing.

    For example, termination-insensitive noninterference of a deterministic command is the case where $\mathit{Pre}$ is equality on low variables and $\mathit{Post}$ is equality on low variables.

**Proof.**
1. This is Clarkson and Schneider's Theorem 2.
2. This follows from [Two-run product of IMP commands](two-run-product-of-imp-commands.md): terminating runs of $c^{(0)} ; c^{(1)}$ from paired states correspond exactly to pairs of terminating runs of $c$.

Part 2 covers only properties of pairs of terminating runs.

## Remarks

The source's claims beyond the statement above. Clarkson and Schneider attribute the reductions in their information-flow examples to those particular formulations being hypersafety. They note that these reductions do not apply to formulations that are hyperliveness, such as possibilistic information-flow policies (§4, footnote 15, p. 1169).

## Depends on

- [Hyperproperty](../../../../Logic/temporal-logic/temporal-specification/hyperproperty.md), [$k$-safety](../../../../Logic/temporal-logic/temporal-specification/is-ksafety.md) and [hyperliveness](../../../../Logic/temporal-logic/temporal-specification/is-hyperliveness.md)
- [Commands of IMP](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/cmd.md)
- [IMP program states](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/state.md)
- [Big-step semantics of IMP](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/big-step.md)
- [Validity of a Hoare triple](valid.md)
- [Pair States](pair-states.md)
- [Two Run Product](two-run-product.md)

## Proof depends on

- [Two-run product of IMP commands](two-run-product-of-imp-commands.md)

## Sources

- M. R. Clarkson and F. B. Schneider, "Hyperproperties", *Journal of Computer Security* 18(6):1157–1210, 2010, <https://www.cs.cornell.edu/info/people/fbs/publications/Hyperproperties.pdf>, Section 2 (p. 1160): a system is a nonempty set of infinite traces. Section 4: sequential self-composition and its use for secure information flow (Barthe et al.), Terauchi and Aiken's 2-safety properties of deterministic programs, which ignore nonterminating traces, parallel self-composition and the $k$-product $S^k$ (p. 1170), and Theorem 2 (p. 1171; every $k$-safety hyperproperty of $S$ reduces to a safety property of $S^k$). Footnote 15 (p. 1169) observes that hyperliveness formulations are not amenable to these reductions. Appendix D (pp. 1197–1198): the proof of Theorem 2, which builds $\hat K$ from the bad things of $K$ once $\Sigma$ and $k$ are fixed.
