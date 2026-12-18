# Decoding model of the second stage

For a topology grammar $G$, a labelling $\ell$ of
the states and label weights $\pi_i(a)$, the decoding model is the hidden Markov model over the
observations $i \in \mathbb{N}$ (the positions) whose initial weight of $s$ is $1$ if $s$ is an
allowed first state and $0$ otherwise, whose transition weight from $s$ to $s'$ is $1$ if the
transition is allowed and $0$ otherwise, and whose emission weight of the position $i$ from
$s$ is $\pi_i(\ell(s))$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (second-stage graph with the virtual evidence $\Pr[\mathrm{topoVE}_i \mid \mathrm{topoState}_i = a]$ equal to the first-stage posterior of $a$) and Background, "Virtual evidence".
