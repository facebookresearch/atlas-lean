# One second-order equation for a rigid reachability constraint

Each constraint of the undecidable rigid reachability family is equivalent to one second-order equation in which one function variable occurs twice.

**Lemma (Ganzinger, Jacquemard and Veanes).** Let $R_u = \{l_i \to r_i : 1 \le i \le m\}$, the sources $s_{t_{id}}$ and the target $t$ be from the [fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md), and let $\Sigma_u$ consist of the symbols of $R_u$ and $f_u$. Let $F$ be a function variable of arity $m + 1$, $\mathrm{cons}$ a new binary function symbol and $\mathrm{nil}$ a new constant. Then for every ground term $t_{id}$ over $\Sigma_{id}$, the constraint $(R_u, s_{t_{id}}, t)$ has a solution if and only if the [second-order equation](second-order-unification-problems.md)

$$F(l_1, \dots, l_m, \mathrm{cons}(t, \mathrm{nil})) \overset{?}{=} \mathrm{cons}(s_{t_{id}}, F(r_1, \dots, r_m, \mathrm{nil}))$$

over $\Sigma_u \cup \{\mathrm{cons}, \mathrm{nil}\}$ has a unifier.

The equation contains one function variable, with two occurrences, and the eight individual variables of the constraint; the argument $\mathrm{cons}(t, \mathrm{nil})$ of its left occurrence is not ground. The equation is computed from $t_{id}$.

## Depends on

- [Fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md)
- [Second-order unification problems](second-order-unification-problems.md)

## Proof depends on

- Lemmas 1 and 2 of M. Veanes, "The relation between second-order unification and simultaneous rigid E-unification" (LICS 1998), which the source cites for both directions. Not yet pages; not read here.

## Expansion

The equation encodes a reduction as a list. Levy and Veanes state the same pattern, with $f$ and $c$ for $\mathrm{cons}$ and $\mathrm{nil}$, as their Lemmas 1 and 2. If $l_1, \dots, l_m$, $r_1, \dots, r_m$ and $t$ are ground terms over $\Sigma$ and $f, c \notin \Sigma$, then every unifier maps $F$, for some $k \ge 0$, to $\lambda z_1 \dots z_{m+1}.\, f(s_1, f(s_2, \dots, f(s_k, z_{m+1}) \dots))$ with terms $s_i$ over $\Sigma$ in $z_1, \dots, z_m$, where either $k = 0$ and $s = t$, or $s = s_1[\vec l]$, $s_i[\vec r] = s_{i+1}[\vec l]$ for $i < k$, and $s_k[\vec r] = t$. Each step $s_i[\vec l] \to^* s_i[\vec r]$ replaces occurrences of left-hand sides by right-hand sides, possibly several at once. Conversely, every reduction of $s$ to $t$ gives such a unifier. Levy and Veanes's Example 3 shows that the side conditions matter: a unifier may map a variable outside $\Sigma$ to make the equation hold without any reduction.

For the constraints here the target $t$ contains variables, so Ganzinger, Jacquemard and Veanes check the side conditions for this family. From a solution $\theta$ of the constraint, whose values lie over $\Sigma_u$ because $\mathrm{cons}$ and $\mathrm{nil}$ cannot occur in them, a unifier is obtained as above. Conversely, a unifier $\theta$ maps $F$ to a list, because $R_u$ is ground and $\mathrm{cons} \notin \Sigma_u$. This gives a reduction of $s_{t_{id}}\theta$ to $t\theta$ in $R_u \cup \{\mathrm{cons}(t\theta, \mathrm{nil}) \to \mathrm{nil}\}$. The values of the source variables $x_0, x_2, y_4, y_6$ reduce to state constants; since $\mathrm{nil}$ does not occur in $R_u$, these reductions never use the extra rule, so they use only rules of $R_u$, and the values are terms over $\Sigma_u$. Hence the extra rule is never used, and $\theta$ solves the constraint.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 4, the language $L_u$ with the first-order variables $x_0, x_1, x_2, y_3, \dots, y_7$, the expansion $L_1$ with $F_u$, cons and nil, equation (6) and Lemma 5 with its proof.
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 3, Lemmas 1 and 2 and Examples 2 and 3.
