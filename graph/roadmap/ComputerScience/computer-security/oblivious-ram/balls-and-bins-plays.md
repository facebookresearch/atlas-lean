# Legal plays and probe traces in the balls-and-bins game

Fix integers $m,b\ge 1$. There are $m$ distinct balls and $m$ cells, both indexed by $[m]=\{1,\ldots,m\}$. Each cell holds at most one ball. Initially ball $i$ is in cell $i$ for every $i\in[m]$, and the player holds no balls. A legal play is a finite sequence of actions starting from this configuration. Each action probes one cell and either takes its ball if the cell is occupied and the player holds fewer than $b$ balls, places a specified held ball into that cell if the cell is empty, or leaves the configuration unchanged. The probe trace records the probed cell indices in order. The hidden action sequence records, for each probe, whether the player took a ball, placed a ball and which ball was placed, or made no change.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Goldreich and R. Ostrovsky, "Software Protection and Simulation on Oblivious RAMs", Journal of the ACM 43(3):431–473 (1996), doi:10.1145/233551.233553, Section 6, proof of Theorem 6, authors' copy pp. 38–39.
