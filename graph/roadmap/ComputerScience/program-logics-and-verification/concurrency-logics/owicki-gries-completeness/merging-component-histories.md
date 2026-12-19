# Merging component histories in arithmetic parallel programs

Let $S=S_1\parallel\cdots\parallel S_n$ be a block of [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md), with precondition $P$. List all variables of $S$ as $x_1,\ldots,x_k$ and choose fresh variables $z,u$. Write $\langle a_1,\ldots,a_m\rangle$ for an injective natural-number coding of finite sequences and $d\mathbin{\frown}a$ for the code obtained by appending $a$ to the sequence coded by $d$. Assume these operations are expressible in the language and that codes are monotone under increasing entries and inserting entries.

Form $S^*$ by the following changes in each component $i$. Write $X=\langle x_1,\ldots,x_k\rangle$ and let $D_i$ be the assignment $z:=z\mathbin{\frown}\langle i,X\rangle$.

- Replace each assignment $A$ outside an await by $\mathbf{await}\ \mathrm{true}\ \mathbf{then}\ (D_i; A)$.
- Prefix the body of each original await by $D_i$.
- In the resulting await bodies, insert $u:=u+x_1+\cdots+x_k+z$ before each assignment, including $D_i$, without instrumenting the inserted assignments again.

Fix a state $\sigma$ defined on the program variables and $z$. For a nonempty set $J\subseteq\{1,\ldots,n\}$ prescribe a remaining command $R_i$ for each $i\in J$, allowing the empty command for a finished component. Call the prescriptions *jointly reachable* if some finite run of $S^*$ starts in a state satisfying $P$ with $z=\langle\rangle$ and $u=0$, ends for some value of $u$ in a state that agrees with $\sigma$ on the program variables and $z$, with those remaining commands, and has the following record coded by $\sigma(z)$: in execution order, record $\langle i,X\rangle$ with the values just before each assignment or await step by component $i$, omitting conditional and loop tests. The run need not have finished.

**Merging lemma.** If each prescription is reachable on its own at the same $\sigma$, then the prescriptions are jointly reachable at $\sigma$.

The final value of $u$ may differ between these runs. The lemma fails if that value is prescribed as well: components that choose between branches of different length without changing $x_1,\ldots,x_k$ or $z$ can add different amounts to $u$.

## Depends on

- [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md)

## Proof depends on

None.

## Sources

- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), 219–232, §2, p. 222 (sequence coding), §3, pp. 222–223 (histories and remaining commands), §4, pp. 224–225 (three changes, recorded subsequence, reachability and Merging Lemma), Appendix, pp. 231–232 (proof).
