# Impossibility of resource monotonicity under the sharing incentive and Pareto efficiency

Let $N$ and $R$ be finite nonempty sets of users and resources, with $n=|N|$. Resource $r$ has real capacity $\Omega_r>0$. Each user $i$ has an unlimited supply of identical tasks, each requiring nonnegative real amounts $\delta_{ir}$ in absolute units, positive for at least one $r$ per user. Resources and tasks are divisible. The number of tasks that $i$ can run with a bundle $b\in\mathbb R_{\ge 0}^R$ is

$$
t_i(b)=\max\{s\in\mathbb R : s\ge 0,\ s\delta_{ir}\le b_r\text{ for all }r\in R\}.
$$

An allocation policy assigns nonnegative bundles $a_i$ to the users for each demand profile and capacity vector, subject to $\sum_{i\in N}a_{ir}\le\Omega_r$ for each $r$. Consider these requirements:

- **Sharing incentive.** Each user $i$ gets $t_i(a_i)\ge t_i(\Omega/n)$, where the equal split $\Omega/n$ has entries $\Omega_r/n$.
- **Pareto efficiency.** Every feasible reallocation that raises one user's task count lowers another's.
- **Resource monotonicity.** Keep the users, resources and absolute task demands fixed. Whenever $\Omega'_r\ge\Omega_r$ for all $r$, the new bundles $a'_i$ satisfy $t_i(a'_i)\ge t_i(a_i)$ for every $i$.

No policy satisfies all three requirements for all choices of $N,R,\delta,\Omega$. Even on the domain $|N|=|R|=2$, the three are incompatible.

## Depends on

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

- [A strict gain over the equal split at equal capacities](strict-gain-at-equal-capacities.md)
- [The sharing incentive forces an equal split of the unchanged resource](equal-split-of-the-unchanged-resource.md)

## Remarks

The source's claims beyond the statement above. Ghodsi et al. conclude that the [Dominant resource fairness mechanism](dominant-resource-fairness-mechanism.md) fails resource monotonicity, since it has the sharing incentive and Pareto efficiency (§6.1.3, p. 8, and Appendix A.2, Theorems 9 and 10, p. 13); those two properties are part of [Dominant resource fairness is Pareto optimal, envy-free and strategyproof](dominant-resource-fairness-is-pareto-optimal-envy-free-and-strategyproof.md). They draw the same conclusion for competitive equilibrium from equal incomes (Table 2, p. 7, and §6.1.3, p. 8); the paper records that this policy has the sharing incentive and Pareto efficiency in Table 2 but does not prove it.

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, [Dominant Resource Fairness: Fair Allocation of Multiple Resource Types](https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf), NSDI 2011, §3 (p. 3, the three requirements), §§4 and 4.1 (p. 4, demands and task counts), §6.1.3 (p. 8, Theorem 6 and its two-user proof), §6.2 (p. 8, continuous allocation) and Appendix A (p. 13, identical tasks in unlimited supply).
