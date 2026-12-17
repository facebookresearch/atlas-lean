# Allocation can keep the same base after removing a disjoint heap

In the RAM small-step semantics, let $C=x:=\mathrm{cons}(E_1,\ldots,E_n)$ with $n\ge 1$. Let $s$ be a store and let $h_0,h_1$ be heaps with disjoint domains; write $\ast$ for disjoint union. If $(C,s,h_0\ast h_1)\leadsto(s',k)$, then the base selected in that step satisfies $m=s'(x)\in\mathbb N$ and $\{m+i-1:1\le i\le n\}\cap\operatorname{dom}(h_0)=\varnothing$. In particular, there is a heap $k_0$ disjoint from $h_1$ such that $(C,s,h_0)\leadsto(s',k_0)$ and $k=k_0\ast h_1$. The heap $k_0$ is $h_0$ extended by the same segment, with value $[\![E_i]\!]_s$ at $m+i-1$ for every $1\le i\le n$.

## Depends on

- [Small-step semantics of Yang and O’Hearn’s RAM language](yang-ohearn-ram-small-step.md)

## Proof depends on

None.

## Sources

- H. Yang and P. O’Hearn, “A Semantic Basis for Local Reasoning,” Foundations of Software Science and Computation Structures (FoSSaCS 2002), LNCS 2303, doi:10.1007/3-540-45931-6_28, Section 4, proof of Lemma 2, allocation case.
