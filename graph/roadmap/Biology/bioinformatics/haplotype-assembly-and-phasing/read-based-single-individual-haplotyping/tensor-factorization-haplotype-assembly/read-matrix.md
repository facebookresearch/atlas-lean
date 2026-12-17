# Unfolded read tensor

**Unfolded read tensor** (Hashemi, Zhu and Vikalo, *BMC Genomics* 19 (Suppl 4) (2018) 191,
Methods). The mode-1 unfolding $\bar R \in \{0, 1\}^{n \times 4m}$ of the read tensor
$\mathcal R \in \{0, 1\}^{n \times m \times 4}$: its entry in row $i$ and column $(j, c)$ is the
$c$-th coordinate of the fibre $\mathcal R_{ij:}$, which is $1$ when read $i$ shows allele $c$ at
site $j$ and $0$ otherwise, in particular when read $i$ does not cover site $j$.
