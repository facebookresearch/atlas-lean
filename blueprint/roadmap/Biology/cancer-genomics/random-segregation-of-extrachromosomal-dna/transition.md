# Viable transition matrix

For a real number $p$, the matrix $M = I + pJ$ on the copy numbers
$\{1, \dots, N\}$: $M_{cc} = 1 - cp$, $M_{cd} = cp/2$ when $|c - d| = 1$, and $M_{cd} = 0$ when
$|c - d| \ge 2$. In the model, each of the $c$ copies in a dividing cell missegregates
independently with probability $p$; to first order in $p$ a random daughter receives $c - 1$, $c$
or $c + 1$ copies with probabilities $cp/2$, $1 - cp$ and $cp/2$, and daughters with $0$ or
$N + 1$ copies are dead. So $M$ is the transition matrix restricted to the viable states, and
$(M^g)_{cd}$ is the fraction, among the $2^g$ potential descendants after $g$ generations of a
founder with $c$ copies, of viable cells with $d$ copies. The definition accepts every real $p$;
the probability model needs $0 < p < 1/N$ (`transition_pos_iff`).

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Methods, "The basic model" (the matrix $M$), and Results, "Mathematical analysis of the basic model" ($M = I + pJ$), <https://doi.org/10.1371/journal.pcbi.1006447>.
