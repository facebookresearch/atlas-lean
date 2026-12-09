# A futility stop has a look at or below its futility cutoff

For arbitrary real sequences of
efficacy cutoffs $c_k$, futility cutoffs $d_k$, efficacy observations $p_k$ and futility
observations $q_k$, a trial with $K$ planned looks continues before look $j$ if $c_i < p_i$ and
$d_i < q_i$ for all $i < j$; it rejects if some $j < K$ is reached with $p_j \le c_j$, and stops for
futility if some $j < K$ is reached with $c_j < p_j$ and $q_j \le d_j$. If the trial stops for
futility, some look $k < K$ has $q_k \le d_k$.
