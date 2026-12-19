# Owicki's calculus for arithmetic parallel programs

For [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md), let $H$ be partial-correctness Hoare logic with assignment by substitution, sequencing, branching, the invariant rule for while loops and consequence using implications true in the given interpretation. Let $H^+$ add the rule deriving $\{P\}\,\mathbf{await}\ b\ \mathbf{then}\ T\,\{Q\}$ from $\{P\land b\}\,T\,\{Q\}$.

For a component $C$ with specification $\{P\}\,C\,\{Q\}$, label each subcommand occurrence $R$ not strictly inside an await by assertions $e_R,f_R$ at entry and exit. The local conditions on these labels are $P\Rightarrow e_C$, $f_C\Rightarrow Q$, and the following, with all implications true in the interpretation:

- For $R=(x:=t)$ require $e_R\Rightarrow f_R[t/x]$, substituting $t$ for free $x$.
- For $R=(U;V)$ require $e_R\Rightarrow e_U$, $f_U\Rightarrow e_V$ and $f_V\Rightarrow f_R$.
- For a conditional with guard $b$ and branches $U,V$ require $e_R\land b\Rightarrow e_U$, $e_R\land\neg b\Rightarrow e_V$, $f_U\Rightarrow f_R$ and $f_V\Rightarrow f_R$.
- For a loop with guard $b$ and body $U$ require $e_R\Rightarrow f_U$, $f_U\land b\Rightarrow e_U$ and $f_U\land\neg b\Rightarrow f_R$.
- For an await with guard $b$ and body $T$ require validity of $\{e_R\land b\}\,T\,\{f_R\}$.

Apt's calculus $O$ extends $H^+$ by the following rules.

- **Parallel composition.** Take $H^+$ proofs of $\{P_i\}\,S_i\,\{Q_i\}$ for $1\le i\le n$, represented by labels satisfying the local conditions. For every labelled $R$ in $S_i$ and every labelled assignment or await $A$ in $S_j$ with $j\ne i$, require an $H^+$ proof of $\{B\land e_A\}\,A\,\{B\}$ for both $B=e_R$ and $B=f_R$. From proofs satisfying these checks infer

    $$
    \Big\{\bigwedge_{i=1}^n P_i\Big\}\ S_1\parallel\cdots\parallel S_n\ \Big\{\bigwedge_{i=1}^n Q_i\Big\}.
    $$

- **Reduction.** From $\{P\}\,S\,\{Q\}$ infer $\{P\}\,S'\,\{Q\}$. Choose a set of variables occurring in $S$ only in assignments whose targets belong to that set. None may be free in **either** $P$ or $Q$. Delete the assignments to those variables, then optionally replace selected occurrences of $\mathbf{await}\ \mathrm{true}\ \mathbf{then}\ x:=t$ by $x:=t$ to obtain $S'$.

## Depends on

- [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md)

## Proof depends on

None.

## Related topics

- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Sources

- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), 219–232, §2, pp. 220–222, in particular Lemma 1 (entry and exit assertions), Definition 1 (interference freedom), the parallel rule on p. 221 and reduction on p. 222.
