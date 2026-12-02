# Leontief multi-resource allocation model

In multi-resource cluster allocation each user's tasks need resources in fixed proportions, so a user values a bundle by how much of its dominant resource it can actually use; sharing incentive, envy-freeness, Pareto optimality and strategyproofness are the standard fairness and incentive properties.

**Model.** There are $n$ agents $N = \{1, \dots, n\}$ and $m$ divisible resources $R$ (for example CPU and memory of a cluster), each normalized to total amount 1. Agent $i$ runs tasks with demand vector $D_i = \langle D_{i1}, \dots, D_{im}\rangle$, where $D_{ir} \ge 0$ is the fraction of the total of resource $r$ one task needs, not all $D_{ir}$ zero. Its *normalized demand* is $d_{ir} = D_{ir} / \max_{r'} D_{ir'}$, so $0 \le d_{ir} \le 1$ and $d_{ir} = 1$ on the agent's *dominant resource*, the one of which a task needs the largest fraction. Tasks are divisible.

**Allocations and utility.** An *allocation* gives agent $i$ a fraction $A_{ir} \ge 0$ of resource $r$, with $\sum_{i \in N} A_{ir} \le 1$ for every $r$. Preferences are Leontief:

$$u_i(A_i) = \max\{\, y \ge 0 : A_{ir} \ge y\, d_{ir} \text{ for all } r \in R \,\},$$

the fraction of its dominant resource the agent can use given its proportional demands. An allocation is *non-wasteful* if each $A_i = y_i d_i$ for some $y_i \ge 0$; then $y_i = u_i(A_i)$ is agent $i$'s *dominant share*.

**Absolute units.** The normalization depends on the totals. Write $\Omega_r > 0$ for the total amount of resource $r$, $\delta_{ir} = \Omega_r D_{ir}$ for the absolute amount of resource $r$ one task of agent $i$ needs, and $a_{ir} = \Omega_r A_{ir}$ for the absolute amount allocated. The number of tasks agent $i$ can run is

$$t_i(a_i) = \max\{\, y \ge 0 : a_{ir} \ge y\, \delta_{ir} \text{ for all } r \in R \,\} = \frac{u_i(A_i)}{\max_{r} D_{ir}} .$$

For fixed totals $u_i$ and $t_i$ differ by a positive factor, so the properties below that compare allocations of one system can use either; resource monotonicity compares two systems with different totals and is stated with $t_i$, holding the absolute task demands $\delta_{ir}$ fixed.

**Properties of a mechanism** (a map from reported demands to allocations):

- *Sharing incentive (SI):* $u_i(A_i) \ge u_i(\langle 1/n, \dots, 1/n\rangle)$ for all $i$: each agent does at least as well as with an equal split of every resource.
- *Envy-freeness (EF):* $u_i(A_i) \ge u_i(A_j)$ for all $i, j$.
- *Pareto optimality (PO):* no allocation makes some agent strictly better off and none worse off.
- *Strategyproofness (SP):* no agent strictly gains, by its true utility, from reporting a false demand vector, whatever the others report; *group strategyproofness (GSP):* in every coalition that misreports, some member does not strictly gain.
- *Resource monotonicity:* if the totals increase from $\Omega$ to $\Omega' \ge \Omega$ (componentwise) while every agent's absolute task demand $\delta_i$ stays the same, then no agent's number of tasks $t_i$ decreases; *population monotonicity:* with the totals unchanged, an agent's leaving decreases no other agent's utility.

*Example.* With 9 CPUs and 18 GB of memory, a task of agent 1 needing $\langle 1 \text{ CPU}, 4 \text{ GB}\rangle$ has $D_1 = \langle 1/9, 2/9\rangle$, $d_1 = \langle 1/2, 1\rangle$ (dominant resource memory), and a task of agent 2 needing $\langle 3 \text{ CPU}, 1 \text{ GB}\rangle$ has $D_2 = \langle 1/3, 1/18\rangle$, $d_2 = \langle 1, 1/6\rangle$ (dominant resource CPU).

*Boundaries.* Divisible resources and divisible tasks are modelling assumptions: real clusters allocate whole tasks on separate machines, and with indivisible demands no mechanism is simultaneously PO, SI and SP. Utilities are ordinal here; no interpersonal comparison is assumed.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version: <https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf> (page numbers 3:1–3:22 as printed there). Section 2.1 (the CPU/RAM example and normalized demands, pp. 3:4–3:5), Section 2.2 ("Rigorous Model": allocations, Leontief utility, non-wasteful allocations, pp. 3:5–3:6), Section 2.3 (SI, EF, PO, SP, p. 3:6), Section 3 (group strategyproofness, p. 3:8), Theorem 5.1 (no mechanism is PO, SI and SP under indivisibilities, in the paper's indivisible model, p. 3:16).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy: <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf> (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 3 (the four required properties and the nice-to-have properties, including population monotonicity and resource monotonicity, "if more resources are added to the system, none of the allocations of the existing users should decrease") and Section 4 (dominant share and dominant resource).
