# Ordinary expansions of a CRPQ

Let $Q(\bar z) = x_1 \xrightarrow{L_1} y_1 \land \cdots \land x_n \xrightarrow{L_n} y_n$ be a [conjunctive regular path query](crpqs-under-injective-semantics.md) over a finite alphabet $\mathbb A$.

**Expansions.** Choose a word $w_i \in L_i$ for each atom. The *expansion* of $Q$ for these words is the conjunctive query obtained as follows. Each atom with $w_i = \epsilon$ is deleted and $y_i$ is replaced by $x_i$ throughout. Each atom with $w_i = a_1 \cdots a_k$, $k \ge 1$, is replaced by the path of atoms $v_0 \xrightarrow{a_1} v_1, \dots, v_{k-1} \xrightarrow{a_k} v_k$, where $v_0 = x_i$ and $v_k = y_i$ after these replacements and $v_1, \dots, v_{k-1}$ are new variables, different for different atoms. The free tuple is the image of $\bar z$. The *variables of the atom* are $v_0, \dots, v_k$; when $v_0$ and $v_k$ are the same variable it counts once.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)

## Proof depends on

None.

## Expansion

Check Section 2.2 for the effect of the empty word on the free tuple. Track the endpoint identifications through all remaining atoms before deciding whether a replacement path has equal endpoints. Check the case of a one-letter word, which needs no internal variables.

## Sources

- Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective Semantics", in *Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2023)*, ACM, 2023, pp. 231–240, doi:10.1145/3584372.3588664; arXiv:2304.06232v1, Section 2.2, for expansions.
