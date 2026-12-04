# An algebraic cylinder for a positive free extension

Let $M=B\otimes\Lambda V$ be a positive relative ordered free extension. A chosen Sullivan cylinder $C_B(M)$ has graded algebra $B\otimes\Lambda(V^0\oplus V^1\oplus sV)$, where the superscripts label copies and $|s_v|=|v|-1$. Its two endpoint maps $i_0,i_1:M\to C_B(M)$ agree on $B$. The differential extends the two copies and has $ds_v=v^1-v^0-p_v$, with $p_v$ in the earlier difference ideal. The diagonal $q:C_B(M)\to M$ identifies the copies and kills $sV$. Such cylinders exist by the inductive extension step.

## Proof sketch

Start with $B$ and its zero difference ideal, and apply the cylinder step in the source generator order. At limits use unions, since each differential is a finite expression in earlier generators. The assignments for $q$ respect the differential because every $p_v$ is in its kernel. The same triangular change at each stage identifies the whole cylinder, as a cochain algebra over its first copy, with $M\otimes P_V$, using pair degrees $|v|-1$. This verifies the construction even with degree-one source generators.

## Depends on

- [Ordered free extensions over a cochain algebra](relative-ordered-free-extension.md)
- [An algebraic family of contractible pairs](contractible-pair-family.md)

## Proof depends on

- [The inductive cylinder extension step](cylinder-extension-step.md)
- [Changing free generators by earlier terms](triangular-generator-change.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.2 pp283–284 and the displayed cylinder/tensor-factor isomorphisms in its proof.
