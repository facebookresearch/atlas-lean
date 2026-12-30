# Intein feedback in a reaction network

The plant has $l+1$ species, with input the
first and output the last, and the controller has $m$ species. Their active C- and N-terminal
segment counts are $c_i,n_i$ and their charges are $q_i=c_i-n_i$. The first $m$ reactions
create one controller molecule each from the empty complex at rates $\mu_i+\theta_i x_L$,
where $x_L$ is the output. Both coefficient vectors are nonnegative and their dot products
with $q$ have opposite strict signs. Each of the other $r$ reactions conserves controller
charge. Plant reactions leave the controller unchanged and depend only on plant levels;
controller reactions can change only the input among plant species and can sense only the
output. There is no separate dilution term. Rates are evaluated on nonnegative states;
`value` reads a concentration or a count as a real number.

## Sources

- S. Anastassov, M. Filo, C. H. Chang and M. Khammash, *A cybergenetic framework for engineering intein-mediated integral feedback control systems*, Nat Commun (2023), Eqs. (1)–(3) and Fig. 2 (not read; unverified).
