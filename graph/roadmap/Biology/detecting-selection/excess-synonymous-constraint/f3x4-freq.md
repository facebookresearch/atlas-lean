# F3x4 codon frequencies

For the frequencies $\pi_{x,p}$ of base $x$ at the codon
positions $p = 1, 2, 3$, the frequency of the codon state $i$ with word $(x_1, x_2, x_3)$ is

$$\pi_i = \frac{\pi_{x_1,1}\pi_{x_2,2}\pi_{x_3,3}}{\sum_j \pi_{y_1,1}\pi_{y_2,2}\pi_{y_3,3}},$$

the sum running over the codon states $j$, with words $(y_1, y_2, y_3)$, and with $a/0$ read as
$0$.

## Sources

- R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis and P. C. Sabeti, "FRESCo: finding regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015), 38, Additional file 8, which determines the equilibrium codon frequencies with an F3X4 estimator.
