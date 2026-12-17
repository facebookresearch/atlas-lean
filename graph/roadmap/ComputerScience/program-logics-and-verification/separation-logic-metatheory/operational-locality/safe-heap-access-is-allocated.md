# A safe primitive heap access addresses an allocated cell

In the RAM small-step semantics, let $C$ be a lookup $x:=[E]$, a mutation $[E]:=F$, or a disposal $\mathrm{dispose}(E)$. For any store $s$ and heap $h$, if $(C,s,h)$ is safe, meaning that no finite sequence of steps from it reaches $\mathrm{fault}$, then $[\![E]\!]_s\in\operatorname{dom}(h)$.

## Depends on

- [Small-step semantics of Yang and O’Hearn’s RAM language](yang-ohearn-ram-small-step.md)

## Proof depends on

None.

## Sources

- H. Yang and P. O’Hearn, “A Semantic Basis for Local Reasoning,” Foundations of Software Science and Computation Structures (FoSSaCS 2002), LNCS 2303, doi:10.1007/3-540-45931-6_28, Section 3 (operational safety) and Section 4, proof of Lemma 2, lookup, mutation, and disposal cases.
