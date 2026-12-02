# Load and time-window feasibility of a fixed route

A fixed route has positions $0, 1, \dots, m + 1$ for some $m \ge 0$: departure from the depot at position $0$, the customer visits in order at positions $1, \dots, m$, and return to the depot at position $m + 1$. Each position $k$ has a time window $[e_k, l_k]$ with $e_k \le l_k$, and each position $k \le m$ has a service time $s_k \ge 0$, with $s_0 = 0$, and a travel time $t_k \ge 0$ to position $k + 1$; all are real numbers, and waiting is allowed. Let $Q$ be a real capacity.

- For a departure time $d$, the *earliest-start schedule* is $E_0(d) = d$ and $E_{k+1}(d) = \max\bigl(e_{k+1},\, E_k(d) + s_k + t_k\bigr)$ for $0 \le k \le m$.
- The route is *time-window feasible* when some times $\tau_0, \dots, \tau_{m+1}$ have $\tau_k \in [e_k, l_k]$ for every $k$ and $\tau_k + s_k + t_k \le \tau_{k+1}$ for $0 \le k \le m$.
- For an initial load $c$ and load changes $\delta_1, \dots, \delta_m$ at the customer visits, the route is *load feasible* when the loads $L_0 = c$ and $L_k = L_{k-1} + \delta_k$ for $1 \le k \le m$ all lie in $[0, Q]$, and it *passes the prefix test* when $c + \sum_{i \le k} \delta_i \in [0, Q]$ for $0 \le k \le m$.

Then:

1. Each $E_k(d)$ is nondecreasing in $d$.

2. The route is time-window feasible if and only if $E_k(e_0) \le l_k$ for $1 \le k \le m + 1$.

3. For delivery-only demands $q_1, \dots, q_m \ge 0$, the route with initial load $\sum_k q_k$ and changes $\delta_k = -q_k$ is load feasible if and only if $\sum_k q_k \le Q$.

4. For every initial load and all load changes, the route is load feasible if and only if it passes the prefix test.

5. For customer visits $j < i$ and $0 \le q \le Q$, the initial load $q$ with the changes $\delta_i = q$ (a pickup of $q$ at visit $i$), $\delta_j = -q$ (a delivery of $q$ at visit $j$) and $0$ at every other visit passes the prefix test, so the load test does not enforce that each pickup precedes its delivery.

## Remarks

The page follows no external source (see Sources). Items 1 and 2 make departing at $\tau_0 = e_0$ without loss of generality: the route is time-window feasible for some departure time in $[e_0, l_0]$ exactly when the earliest-start schedule from $e_0$ meets every deadline. By item 4, capacity is a condition on the prefix loads only, and item 5 shows that it certifies capacity and nothing more: when each delivery is paired with a pickup, visiting the pickup before its delivery is a separate precedence constraint.

## Sources

- The statement is derived on this page from its definitions and the linked results; no external source is followed.
