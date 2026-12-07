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

Levy and Veanes's Lemma 1 describes the list encoding for terms $l_i,r_i,s,t$ over $\Sigma$ and a substitution $\theta$. Write $\vec l\theta=(l_1\theta,\ldots,l_m\theta)$ and likewise for $\vec r\theta$. Assume $l_1\theta,\ldots,l_m\theta,t\theta$ are ground over $\Sigma$, and $f,c$ are fresh. Then $\theta$ solves their equation exactly when $F\theta$ has the form of a chain of $k\ge0$ applications of $f$, ending in its last argument, with entries $s_i(\vec z)$ built from $\Sigma$ and the first $m$ arguments. For $k=0$ the requirement is **$s\theta=t\theta$**. For $k>0$ the successive equalities are

$$s\theta=s_1(\vec l\theta),\qquad s_i(\vec r\theta)=s_{i+1}(\vec l\theta)\ (1\le i<k),\qquad s_k(\vec r\theta)=t\theta.$$

The substitution on the endpoints matters even for the empty list. With $s=x$, $t=a$, $x\theta=a$ and $F\theta$ the last-argument projection, both sides become $f(a,c)$ although $x$ and $a$ are different terms.

Lemma 2 additionally assumes every $r_i\theta$ is ground over $\Sigma$ and $F$ is fresh for $\theta$. An extension of $\theta$ to $F$ solves the equation iff $s\theta$ is ground over $\Sigma$ and $s\theta\to^*_{R\theta}t\theta$. Example 3 shows why the ground-over-$\Sigma$ condition cannot simply be dropped.

For the constraints here the target $t$ contains variables, so Ganzinger, Jacquemard and Veanes check the side conditions for this family. From a solution $\theta$ of the constraint, whose values lie over $\Sigma_u$ because $\mathrm{cons}$ and $\mathrm{nil}$ cannot occur in them, a unifier is obtained as above. Conversely, a unifier $\theta$ maps $F$ to a list, because $R_u$ is ground and $\mathrm{cons} \notin \Sigma_u$. This gives a reduction of $s_{t_{id}}\theta$ to $t\theta$ in $R_u \cup \{\mathrm{cons}(t\theta, \mathrm{nil}) \to \mathrm{nil}\}$. The values of the source variables $x_0, x_2, y_4, y_6$ reduce to state constants; since $\mathrm{nil}$ does not occur in $R_u$, these reductions never use the extra rule, so they use only rules of $R_u$, and the values are terms over $\Sigma_u$. Hence the extra rule is never used, and $\theta$ solves the constraint.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 4, the language $L_u$ with the first-order variables $x_0, x_1, x_2, y_3, \dots, y_7$, the expansion $L_1$ with $F_u$, cons and nil, equation (6) and Lemma 5 with its proof.
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: Section 3, Lemmas 1 and 2 and Examples 2 and 3.
