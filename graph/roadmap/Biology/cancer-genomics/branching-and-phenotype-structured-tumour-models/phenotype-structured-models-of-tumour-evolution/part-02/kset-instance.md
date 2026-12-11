# Instances of the max $k$-set log-rank decision problem

An instance is a quadruple
$(c, R, k, (s, a, b))$ of

* the censoring list $c = (c_1, \dots, c_m)$ of the $m$ patients, listed in increasing order of
  survival time ($c_j$ true when the death of patient $j$ is observed);
* the list $R$ of the $n$ rows of the mutation matrix, row $g$ listing for gene $g$ whether it is
  mutated in each patient;
* the size $k$;
* the threshold $B = (-1)^s a / b$, with $s$ a sign bit and $a, b$ natural numbers.

Survival times are given by the order of the patients: with no ties, the source takes them to be
$t_j = j$.
