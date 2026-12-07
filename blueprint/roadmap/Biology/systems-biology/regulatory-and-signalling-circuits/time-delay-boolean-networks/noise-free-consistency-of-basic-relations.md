# Noise-free consistency of basic relations

This page is about identifying a time-delay Boolean network of indegree $2$ from noise-free samples. For one target gene and one pair of input genes, it says which of the eight basic prerequisite relations a table of sample counts supports, and how these relations are combined.

**Setting.** Genes $v_1,\dots,v_n$ take states in $\{0,1\}$ (off/on). Writing $v_i'$ for the state of $v_i$ at $t+1$, each sample is an input/output pair (expression profile at $t$, profile at $t+1$). The dual of a gene state $v$ is $\bar v = 1 - v$. A Boolean function $g$ of input genes is a *prerequisite* for a target $z$, written $g \prec z$, when the on-status of $g$ at time $t$ is necessary for the on-status of $z$ at time $t+1$. So if $g(t) = 0$ then $z(t+1) = 0$.

**Count table.** For target $v_i$ and each input pair $(v_j, v_h)$, tabulate the counts $m_{abc}$ of samples with $(v_j, v_h, v_i') = (a, b, c)$, for $a,b,c\in\{0,1\}$, and mark cells positive or zero. The eight basic relations are $(\ell_j \text{ or } \ell_h)\prec v_i'$ and $(\ell_j \text{ or } \ell_h)\prec \bar v_i'$, with $\ell_j\in\{v_j,\bar v_j\}$ and $\ell_h\in\{v_h,\bar v_h\}$. These run from $(v_j \text{ or } v_h)\prec v_i'$ to $(\bar v_j\text{ or }\bar v_h)\prec \bar v_i'$. Each basic relation forbids exactly one cell, namely the input $(a,b)$ that makes the clause false paired with output $c = 1$ (or $c = 0$ for $\bar v_i'$). This cell is the relation's *forbidden cell*.

**Definition.** Fix a target $v_i$ and an input pair $(v_j, v_h)$. A relation is consistent if its forbidden cell has count $0$; several consistent relations toward the same output are combined with "and" into one prerequisite function.

## Expansion

Restricting the search to indegree $2$ makes the candidate set polynomial: $\binom{n}{2}$ input pairs per target, eight basic hypotheses each.

## Sources

- T.-H. Chueh, H. H.-S. Lu, "Inference of biological pathway from gene expression profiles by time delay boolean networks", PLoS ONE 7(8) (2012) e42095, section Identification Algorithm and Table 2, <https://doi.org/10.1371/journal.pone.0042095>, PMCID PMC3432056.
