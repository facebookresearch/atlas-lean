# Muse–Gaut codon rate matrix

Let the codon states $i$ have codon words `nuc i` of three
bases, numbered $0, 1, 2, 3$ for $A, C, G, T$, and amino acids `aa i`; let $\pi_{x,p}$ be the
frequency of base $x$ at codon position $p$, $\kappa$ the transition/transversion ratio, and $s$
and $r$ the synonymous and nonsynonymous rates. For codon states $i \ne j$ whose words differ at
exactly one position $p$, where $j$ has base $x$, the rate from $i$ to $j$ is

$$q_{ij} = \begin{cases} s\kappa\pi_{x,p} & \text{for a synonymous transition,} \\
  s\pi_{x,p} & \text{for a synonymous transversion,} \\
  r\kappa\pi_{x,p} & \text{for a nonsynonymous transition,} \\
  r\pi_{x,p} & \text{for a nonsynonymous transversion,} \end{cases}$$

a change being synonymous when $i$ and $j$ have the same amino acid and a transition when it is
$A \leftrightarrow G$ or $C \leftrightarrow T$. For codon states $i \ne j$ whose words do not
differ at exactly one position, $q_{ij} = 0$, and $q_{ii} = -\sum_{k \ne i} q_{ik}$.

## Sources

- R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo: finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015), 38, Additional file 8, which gives these rates with $s = 1$ and $r = R$, the nonsynonymous/synonymous ratio, and, in its window models, with $s = \alpha$ and $r = \beta R$.
