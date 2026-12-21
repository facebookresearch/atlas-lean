# Two-run product of IMP commands

Use the while-language [IMP](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/cmd.md), whose variables are $x_i$ for $i \in \mathbb{N}$ and whose [states](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/state.md) are functions $\sigma : \mathbb{N} \to \mathbb{N}$, with its [big-step semantics](../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/big-step.md) $\langle c, s \rangle \Downarrow t$. For $\rho : \mathbb{N} \to \mathbb{N}$, let $c[\rho]$ [rename](rename-3.md) every variable $x_i$ in $c$ to $x_{\rho(i)}$. The [two-run product](two-run-product.md) of $c$ is $c^{(0)} ; c^{(1)}$, the sequence of the two copies
- $c^{(0)} = c[i \mapsto 2i]$;
- $c^{(1)} = c[i \mapsto 2i + 1]$.

[Pair states](pair-states.md) by $\langle s_0, s_1\rangle(2i) = s_0(i)$ and $\langle s_0, s_1\rangle(2i + 1) = s_1(i)$; every state is the pair of exactly one pair of states ([Pair States Equiv](pair-states-equiv.md)).

**Theorem.** For every command $c$ and all states $s_0, s_1, t_0, t_1$: $\langle c, s_0 \rangle \Downarrow t_0$ and $\langle c, s_1 \rangle \Downarrow t_1$ hold if and only if $\langle c^{(0)} ; c^{(1)}, \langle s_0, s_1\rangle \rangle \Downarrow \langle t_0, t_1 \rangle$. The two runs need not have the same length or make the same control choices.

The correspondence concerns pairs of terminating runs and their initial and final states only. It says nothing about divergence, timing or intermediate states.

## Sources

- M. R. Clarkson and F. B. Schneider, "Hyperproperties", *Journal of Computer Security* 18(6):1157–1210, 2010, <https://www.cs.cornell.edu/info/people/fbs/publications/Hyperproperties.pdf>, Section 4: the sequential self-composition $P ; P'$ of a program with a copy in which every variable is renamed to a fresh primed variable, used to verify secure information flow as a trace property of $P ; P'$ over terminating executions (after Barthe et al.).
