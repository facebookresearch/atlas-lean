# Negative heap assertions and exact heaps

An *extended heap* maps each location in its finite domain either to a stored value $v \in \mathrm{Val}$ or to a distinguished *deallocated* sentinel $\bot$, enabling *negative heap assertions* $E \not\mapsto$ that witness deallocation locally and restore soundness of the frame rule for under-approximate reasoning.

In standard partial heaps $h : \mathrm{Loc} \rightharpoonup \mathrm{Val}$, freeing a cell at $\ell$ simply removes $\ell$ from $\mathrm{dom}(h)$, which breaks the under-approximate frame rule: a post-state in which $\ell$ was freed could be framed with $\ell \mapsto v$, yielding a state unreachable from the framed precondition. Extended heaps resolve this by taking

$$h : \mathrm{Loc} \rightharpoonup \mathrm{Val} \cup \{\bot\},$$

with disjoint-domain union $\bullet$ as the separation-algebra composition. The *negative points-to assertion* $E \not\mapsto$ holds on $(s, h)$ iff $\mathrm{dom}(h) = \{\llbracket E \rrbracket_s\}$ and $h(\llbracket E \rrbracket_s) = \bot$. Disposing $\ell$ transitions $\ell \mapsto v$ to $\ell \not\mapsto$ rather than $\mathrm{emp}$, so $\ell \not\mapsto \ast \ell \mapsto w$ is unsatisfiable and framing cannot re-introduce a freed location.

## Depends on

- [Separation algebras](../abstract-separation-logic/separation-algebras.md)

## Proof depends on

None.

## Sources

- P. Maksimović, C. Cronjäger, A. Lööw, J. Sutherland and P. Gardner, "Exact Separation Logic: Towards Bridging the Gap Between Verification and Bug-Finding", *Proceedings of ECOOP 2023*, LIPIcs 263, Schloss Dagstuhl, 2023, Article 19, [DOI 10.4230/LIPIcs.ECOOP.2023.19](https://doi.org/10.4230/LIPIcs.ECOOP.2023.19), Sections 2 and 3.
